(* expect: Error: The value "t" has type *)
(* A transition must be validated before it runs (ADR 0015): apply takes a
   Transition.checked, not a raw transition. *)
let schema = Memory.schema "transition_unchecked"

let reg =
  Memory.register ~schema ~name:"r" ~measure:Unitless
    ~get:(fun (m : int64) -> m)
    ~set:(fun _ v -> v)

let t = Transition.set reg (Expr.ctx_int 1L)

let env : (unit, int64, int) Env.t =
  Env.after (Env.before () 0L)
    (Outcome.of_set
       (Result.get_ok (Candidate_set.of_list ~id:string_of_int [])))

let _ = Transition.apply env t
