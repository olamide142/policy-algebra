(* LRU and LFU cache eviction with event-driven history (ADR 0008).

   The policy decides only *which entry to evict*. The history it ranks by
   is changed by *accesses*, which are events, not decisions:
   - an access (hit or insertion) applies the policy's [on_event] transition
     with the accessed entry as the event's candidate;
   - an eviction is a decision; its transition can update the evicted
     entry's memory.

   Memory: tables [last_access] (tick) and [count] (access), keyed by cache
   key. The driver [run] is the cache mechanism (membership, capacity),
   which is outside the algebra, as it would be in a runtime. *)

open Policy_algebra

type entry = { key : string }
type snapshot = { now : int64 }

type memory = {
  last_access : (string * int64) list;
  count : (string * int64) list;
}

let empty = { last_access = []; count = [] }
let tick = Value.Measure.Named "tick"
let access = Value.Measure.Named "access"
let schema = Memory.schema "cache"

let table name measure get set =
  Memory.table ~schema ~name ~measure
    ~find:(fun m k -> List.assoc_opt k (get m))
    ~set:(fun m k v -> set m ((k, v) :: List.remove_assoc k (get m)))

let last_access_t =
  table "last_access" tick
    (fun m -> m.last_access)
    (fun m l -> { m with last_access = l })

let count_t =
  table "count" access (fun m -> m.count) (fun m l -> { m with count = l })

let now () =
  Expr.snapshot
    (Env.lift_snapshot
       (Feature.snapshot ~namespace:"cache" ~name:"now" ~ty:Value.Int
          ~measure:tick (fun s -> Some s.now)))

let id e = e.key

(* Every cached entry has been accessed (insertion is an access), so a
   missing [last_access] would be a driver bug: no default, so it surfaces
   as Missing_feature. A count starts at 0. *)
let last_access = Expr.field (Env.table last_access_t ~id ~default:None)
let access_count = Expr.field (Env.table count_t ~id ~default:(Some 0L))

let lru =
  Stateful.make
    ~decide:Policy.(rank [ asc last_access ] >>> first)
    ~observe:Outcome.of_selection ~transition:Transition.unchanged
  |> Stateful.on_event (Transition.set_each last_access_t (now ()))

(* LFU with LRU tie-breaking. An evicted entry's count is reset, so a key
   that comes back starts again from its first access. *)
let lfu =
  Stateful.make
    ~decide:Policy.(rank [ asc access_count; asc last_access ] >>> first)
    ~observe:Outcome.of_selection
    ~transition:(Transition.set_each count_t (Expr.int 0L))
  |> Stateful.on_event
       Transition.(
         all
           [
             set_each count_t Expr.(add access_count (int 1L));
             set_each last_access_t (now ());
           ])

let set_of keys =
  Result.get_ok (Candidate_set.of_list ~id (List.map (fun key -> { key }) keys))

(* The cache mechanism. Access i happens at tick i. Returns, for each
   access, the evicted key if any. *)
let run policy ~capacity accesses =
  match Stateful.check policy with
  | Error es -> Error (String.concat "; " (List.map Error.to_string es))
  | Ok c ->
      let ( let* ) = Result.bind in
      let rec go t cached memory acc = function
        | [] -> Ok (List.rev acc)
        | k :: rest ->
            let s = { now = Int64.of_int t } in
            if List.mem k cached then
              let* memory = Stateful.react c ~memory s (set_of [ k ]) in
              go (t + 1) cached memory (None :: acc) rest
            else
              let* cached, memory, evicted =
                if List.length cached < capacity then Ok (cached, memory, None)
                else
                  let* sel, memory =
                    Stateful.step c ~memory s (set_of cached)
                  in
                  match Selection.ids sel with
                  | [ e ] ->
                      Ok (List.filter (fun x -> x <> e) cached, memory, Some e)
                  | _ -> Ok (cached, memory, None)
              in
              let* memory = Stateful.react c ~memory s (set_of [ k ]) in
              go (t + 1) (cached @ [ k ]) memory (evicted :: acc) rest
      in
      Result.map_error Error.to_string (go 0 [] empty [] accesses)
