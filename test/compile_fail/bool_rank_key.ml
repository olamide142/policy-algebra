(* expect: Error: This expression has type *)
(* README 10.3: a Boolean expression cannot be an integer rank key. *)
let _ = Policy.rank [ Policy.asc (Expr.field flag) ]
