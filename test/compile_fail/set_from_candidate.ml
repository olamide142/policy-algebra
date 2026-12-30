(* expect: Error: This expression has type *)
(* A register holds one value per step, so its new value is a context
   expression: it cannot read a candidate feature. Per-candidate writes go
   through Transition.set_each on a table. *)
let schema = Memory.schema "set_from_candidate"

let reg =
  Memory.register ~schema ~name:"r" ~measure:Unitless
    ~get:(fun (m : int64) -> m)
    ~set:(fun _ v -> v)

let _ = Transition.set reg (Expr.field (Env.lift n))
