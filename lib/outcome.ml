(* Decision summaries for transitions. See outcome.mli. *)

type 'c t = {
  selected : 'c Candidate_set.entry list;
  accepted : bool;
  value : int64 option;
}

let accepted selected = { selected; accepted = true; value = None }
let of_set s = accepted (Candidate_set.entries s)
let of_selection s = accepted (Selection.entries s)
let of_allocation a = accepted (Allocation.selected a)

let of_verdict = function
  | Verdict.Accepted s -> of_selection s
  | Verdict.Rejected _ -> { selected = []; accepted = false; value = None }

let of_number n = { selected = []; accepted = true; value = Some n }

let selected_ids o =
  List.map (fun (e : _ Candidate_set.entry) -> e.id) o.selected
