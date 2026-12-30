(* Dominant Resource Fairness by progressive filling (ADR 0022).

   Ghodsi et al., "Dominant Resource Fairness: Fair Allocation of Multiple
   Resource Types" (NSDI 2011). Each user runs identical tasks with a demand
   vector. A user's dominant share is the largest of its per-resource shares
   [used_r / capacity_r]. Each step launches one task, for the user with the
   smallest dominant share among those whose next task fits in the free
   capacity; ties go to the smaller id.

   Memory: tables [cpu_used] and [mem_used], per user (default 0).
   Snapshot: the cluster's capacity and its currently free resources, which a
   scheduler observes; this example's driver derives the free resources from
   the memory, as a cluster with no task completions would.
   Decide:
     filter (cpu_demand <= cpu_free && mem_demand <= mem_free)
     >>> rank [asc_rat (max (cpu_used / cpu_capacity) (mem_used / mem_capacity))]
     >>> first
   Transition: the selected user's usage grows by its task's demand.

   Shares are exact rationals. Both shares are unitless (cpu/cpu, mem/mem), so
   [max] of them type-checks; a share of mismatched units, such as
   [cpu_used / mem_capacity], is rejected by [Check] when combined with them.
   Rounded shares, such as [floor (1000 * used / capacity)], can tie users
   whose exact shares differ (counterexample C17). *)

open Policy_algebra

type user = { name : string; cpu_demand : int64; mem_demand : int64 }

type snapshot = {
  cpu_capacity : int64;
  mem_capacity : int64;
  cpu_free : int64;
  mem_free : int64;
}

type memory = { cpu : (string * int64) list; mem : (string * int64) list }

let cpu_unit = Value.Measure.Named "cpu"
let mem_unit = Value.Measure.Named "gb"
let empty = { cpu = []; mem = [] }
let schema = Memory.schema "drf"

let cpu_used =
  Memory.table ~schema ~name:"cpu_used" ~measure:cpu_unit
    ~find:(fun m id -> List.assoc_opt id m.cpu)
    ~set:(fun m id v -> { m with cpu = (id, v) :: List.remove_assoc id m.cpu })

let mem_used =
  Memory.table ~schema ~name:"mem_used" ~measure:mem_unit
    ~find:(fun m id -> List.assoc_opt id m.mem)
    ~set:(fun m id v -> { m with mem = (id, v) :: List.remove_assoc id m.mem })

let snap name measure get =
  Env.lift_snapshot
    (Feature.snapshot ~purity:Pure ~namespace:"drf" ~name ~ty:Value.Int ~measure
       (fun s -> Some (get s)))

let cpu_capacity = snap "cpu_capacity" cpu_unit (fun s -> s.cpu_capacity)
let mem_capacity = snap "mem_capacity" mem_unit (fun s -> s.mem_capacity)
let cpu_free = snap "cpu_free" cpu_unit (fun s -> s.cpu_free)
let mem_free = snap "mem_free" mem_unit (fun s -> s.mem_free)

let demand name measure get =
  Env.lift
    (Feature.candidate ~purity:Pure ~namespace:"drf" ~name ~ty:Value.Int
       ~measure (fun (_ : snapshot) u -> Some (get u)))

let cpu_demand = demand "cpu_demand" cpu_unit (fun u -> u.cpu_demand)
let mem_demand = demand "mem_demand" mem_unit (fun u -> u.mem_demand)
let id u = u.name
let cpu = Expr.field (Env.table cpu_used ~id ~default:(Some 0L))
let mem = Expr.field (Env.table mem_used ~id ~default:(Some 0L))

let dominant_share =
  Expr.Rat.(
    max_
      (ratio cpu (Expr.snapshot cpu_capacity))
      (ratio mem (Expr.snapshot mem_capacity)))

let fits =
  Expr.(
    and_
      (le (field cpu_demand) (snapshot cpu_free))
      (le (field mem_demand) (snapshot mem_free)))

let policy =
  Stateful.make
    ~decide:Policy.(filter fits >>> rank [ asc_rat dominant_share ] >>> first)
    ~observe:Outcome.of_selection
    ~transition:
      (Transition.all
         [
           Transition.set_each cpu_used (Expr.add cpu (Expr.field cpu_demand));
           Transition.set_each mem_used (Expr.add mem (Expr.field mem_demand));
         ])

let users l =
  Candidate_set.of_list ~id
    (List.map (fun (name, c, m) -> { name; cpu_demand = c; mem_demand = m }) l)

let total l = List.fold_left (fun acc (_, v) -> Int64.add acc v) 0L l

(* Progressive filling: step until no task fits or [max_steps] is reached.
   Returns the users chosen, in order, and the final memory. *)
let run ?(max_steps = 1000) ~cpu_capacity ~mem_capacity users_list =
  match (Stateful.check policy, users users_list) with
  | Error errs, _ -> Error (List.map Error.to_string errs)
  | _, Error e -> Error [ Error.to_string e ]
  | Ok checked, Ok cands ->
      let rec loop n m acc =
        if n >= max_steps then Ok (List.rev acc, m)
        else
          let s =
            {
              cpu_capacity;
              mem_capacity;
              cpu_free = Int64.sub cpu_capacity (total m.cpu);
              mem_free = Int64.sub mem_capacity (total m.mem);
            }
          in
          match Stateful.step checked ~memory:m s cands with
          | Error e -> Error [ Error.to_string e ]
          | Ok (sel, m') -> (
              match Selection.ids sel with
              | [] -> Ok (List.rev acc, m)
              | x :: _ -> loop (n + 1) m' (x :: acc))
      in
      loop 0 empty []
