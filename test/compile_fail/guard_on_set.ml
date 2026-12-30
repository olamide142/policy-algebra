(* expect: Error: This expression has type *)
(* A guard checks a selection, not an unranked candidate set. *)
let _ = Policy.(filter Expr.true_ >>> guard Expr.true_)
