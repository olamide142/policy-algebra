(* expect: Error: This expression has type *)
(* The members witness fixes the input collection: counting a selection's
   members is not a policy over a candidate set. *)
let _ = Policy.(filter (Expr.field flag) >>> count Of_selection)
