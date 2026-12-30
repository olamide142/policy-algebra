(* expect: Error: The value "c" has type *)
(* A composition must be validated before it runs (ADR 0015): Compose.step
   takes a Compose.checked, which only Compose.check returns. *)
let a : (unit, int64, int, int64) Stateful.checked =
  match
    Stateful.check
      (Stateful.make
         ~decide:(Policy.compute (Expr.ctx_int 1L))
         ~observe:Outcome.of_number ~transition:Transition.unchanged)
  with
  | Ok c -> c
  | Error _ -> assert false

let c = Compose.(par (atom a) (atom a))

let _ =
  Compose.step c ~memory:0L ()
    (Result.get_ok (Candidate_set.of_list ~id:string_of_int []))
