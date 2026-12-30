(* Explicit accept / reject outcomes. See verdict.mli. The type is a plain
   variant, so it is injective and can appear in policy type indices. *)

type 'b t =
  | Accepted of 'b
  | Rejected of { reason : string; violations : string list }

let is_accepted = function Accepted _ -> true | Rejected _ -> false

let to_string show = function
  | Accepted b -> "accepted: " ^ show b
  | Rejected { reason; violations = [] } -> "rejected by " ^ reason
  | Rejected { reason; violations } ->
      Printf.sprintf "rejected by %s (violations: %s)" reason
        (String.concat ", " violations)
