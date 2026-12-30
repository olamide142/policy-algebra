(* Decision summaries for transitions. See outcome.mli. *)

type 'c t = { selected : 'c Candidate_set.entry list; accepted : bool }

let of_set s = { selected = Candidate_set.entries s; accepted = true }
let of_selection s = { selected = Selection.entries s; accepted = true }
let of_allocation a = { selected = Allocation.selected a; accepted = true }

let of_verdict = function
  | Verdict.Accepted s -> of_selection s
  | Verdict.Rejected _ -> { selected = []; accepted = false }

let selected_ids o =
  List.map (fun (e : _ Candidate_set.entry) -> e.id) o.selected
