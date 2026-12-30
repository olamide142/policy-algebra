(* An epsilon-greedy multi-armed bandit (ADR 0011).

   Decide (README 15.7): with probability epsilon explore, choosing an arm
   uniformly at random; otherwise exploit, choosing the arm with the best
   estimated mean reward. All randomness comes from the snapshot's [seed]:

     if_ (uniform[explore](1000) < epsilon_milli)
         (rank [asc uniform[arm](2^62)] >>> take 1)        explore
         (rank [desc estimate] >>> take 1)                 exploit

   Memory: tables [pulls] (pull) and [total] (reward). The estimate is
   floor(total * 1000 / max(pulls, 1)), in reward/pull scaled by 1000; an
   unplayed arm estimates 0.

   Learning happens on a *reward event* (ADR 0008): after an arm is played,
   the caller reports the reward in the snapshot and applies [react] with
   that arm: pulls += 1, total += reward. *)

open Policy_algebra

type arm = { name : string }
type snapshot = { seed : int64; reward : int64 }
type memory = { pulls : (string * int64) list; total : (string * int64) list }

let empty = { pulls = []; total = [] }

module M = Value.Measure

let pull = M.Named "pull"
let reward_unit = M.Named "reward"
let schema = Memory.schema "bandit"

let table name measure get set =
  Memory.table ~schema ~name ~measure
    ~find:(fun m k -> List.assoc_opt k (get m))
    ~set:(fun m k v -> set m ((k, v) :: List.remove_assoc k (get m)))

let pulls_t =
  table "pulls" pull (fun m -> m.pulls) (fun m l -> { m with pulls = l })

let total_t =
  table "total" reward_unit (fun m -> m.total) (fun m l -> { m with total = l })

let id a = a.name
let pulls = Expr.field (Env.table pulls_t ~id ~default:(Some 0L))
let total = Expr.field (Env.table total_t ~id ~default:(Some 0L))

let seed () =
  Expr.snapshot
    (Env.lift_snapshot
       (Feature.snapshot ~namespace:"bandit" ~name:"seed" ~ty:Value.Int
          ~measure:Unitless (fun s -> Some s.seed)))

let reward () =
  Expr.snapshot
    (Env.lift_snapshot
       (Feature.snapshot ~namespace:"bandit" ~name:"reward" ~ty:Value.Int
          ~measure:reward_unit (fun s -> Some s.reward)))

let estimate = Expr.(div_floor (mul total (int 1000L)) (max_ pulls (int 1L)))
let greedy = Policy.(rank [ desc estimate ] >>> first)

let policy ~epsilon_milli =
  Stateful.make
    ~decide:
      Policy.(
        if_
          Expr.(
            lt
              (uniform ~seed:(seed ()) ~stream:"explore" (int 1000L))
              (int epsilon_milli))
          (rank
             [
               asc
                 (Expr.uniform ~seed:(seed ()) ~stream:"arm"
                    (Expr.int 0x4000000000000000L));
             ]
          >>> first)
          greedy)
    ~observe:Outcome.of_selection ~transition:Transition.unchanged
  |> Stateful.on_event
       Transition.(
         all
           [
             set_each pulls_t Expr.(add pulls (int 1L));
             set_each total_t Expr.(add total (reward ()));
           ])

let arms names =
  Result.get_ok
    (Candidate_set.of_list ~id (List.map (fun name -> { name }) names))

(* Play [rounds] rounds against arms paying 1 with the given probabilities
   (per mille). Round t uses seed [base + t] for the policy and an
   independent stream for the environment, so a run is reproducible. Returns
   the pull counts per arm. *)
let play policy ~base ~rounds probabilities =
  match Stateful.check policy with
  | Error es -> Error (String.concat "; " (List.map Error.to_string es))
  | Ok c ->
      let set = arms (List.map fst probabilities) in
      let rec go t memory =
        if t = rounds then Ok memory
        else
          let seed = Int64.add base (Int64.of_int t) in
          match Stateful.step c ~memory { seed; reward = 0L } set with
          | Error e -> Error (Error.to_string e)
          | Ok (sel, memory) -> (
              match Selection.ids sel with
              | [ a ] -> (
                  let p = List.assoc a probabilities in
                  let roll =
                    Option.get
                      (Value.uniform ~seed ~stream:"environment"
                         ~candidate:(Some a) ~bound:1000L)
                  in
                  let reward = if roll < p then 1L else 0L in
                  match
                    Stateful.react c ~memory { seed; reward } (arms [ a ])
                  with
                  | Ok memory -> go (t + 1) memory
                  | Error e -> Error (Error.to_string e))
              | _ -> Error "no arm chosen")
      in
      Result.map
        (fun m ->
          List.map
            (fun (a, _) ->
              (a, Option.value ~default:0L (List.assoc_opt a m.pulls)))
            probabilities)
        (go 0 empty)
