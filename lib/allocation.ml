type decision =
  | Selected of { cost : int64 }
  | Skipped of { cost : int64; remaining : int64 }

(* Single-resource greedy allocations. See allocation.mli.

   Only [budget] and [remaining] are stored; [used] is derived as
   [budget - remaining], so [used + remaining = budget] holds by
   construction. [decisions] records one entry per ranked candidate, in scan
   order, for diagnostics and for [verify]. *)
type 'c t = {
  budget : int64;
  remaining : int64;
  selected : 'c Candidate_set.entry list;
  decisions : (string * decision) list;
}

(* README section 7.4. Loop invariant: 0 <= remaining <= budget. A candidate
   is accepted only when 0 <= c <= remaining, so [remaining - c] can neither
   go negative nor overflow. The scan never stops early: every candidate's
   cost is evaluated, so a missing or negative cost is reported even when the
   budget is already exhausted. *)
let greedy_pack ~budget ~cost ranked =
  if Int64.compare budget 0L < 0 then Error (Error.Negative_budget budget)
  else
    let rec go remaining selected decisions = function
      | [] ->
          Ok
            {
              budget;
              remaining;
              selected = List.rev selected;
              decisions = List.rev decisions;
            }
      | (e : _ Candidate_set.entry) :: rest -> (
          match cost e with
          | Error err -> Error err
          | Ok c when Int64.compare c 0L < 0 ->
              Error (Error.Negative_cost { candidate = e.id; cost = c })
          | Ok c when Int64.compare c remaining <= 0 ->
              go (Int64.sub remaining c) (e :: selected)
                ((e.id, Selected { cost = c }) :: decisions)
                rest
          | Ok c ->
              go remaining selected
                ((e.id, Skipped { cost = c; remaining }) :: decisions)
                rest)
    in
    go budget [] [] (Ranked.entries ranked)

let budget t = t.budget
let remaining t = t.remaining
let used t = Int64.sub t.budget t.remaining
let selected t = t.selected
let ids t = List.map (fun (e : _ Candidate_set.entry) -> e.id) t.selected
let decisions t = t.decisions

(* Independent re-check of the invariants from the stored data alone: the
   selected costs (summed with overflow checking) equal [used], the
   selected ids match the [Selected] entries of the log, and no id repeats.
   Tests call this on every generated allocation. *)
let verify t =
  let nonneg x = Int64.compare x 0L >= 0 in
  let selected_costs =
    List.filter_map
      (function _, Selected { cost } -> Some cost | _, Skipped _ -> None)
      t.decisions
  in
  let sum =
    List.fold_left
      (fun acc c ->
        Option.bind acc (fun s ->
            if nonneg c then Value.checked_add s c else None))
      (Some 0L) selected_costs
  in
  let ids = ids t in
  let logged =
    List.filter_map
      (function id, Selected _ -> Some id | _, Skipped _ -> None)
      t.decisions
  in
  nonneg t.budget && nonneg t.remaining
  && Int64.compare t.remaining t.budget <= 0
  && (match sum with Some s -> Int64.equal s (used t) | None -> false)
  && List.equal String.equal ids logged
  && List.length (List.sort_uniq String.compare ids) = List.length ids
