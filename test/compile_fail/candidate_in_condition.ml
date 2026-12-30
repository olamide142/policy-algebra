(* expect: Error: This expression has type *)
(* A conditional's test is a context expression: it cannot read a candidate
   feature, because that feature's candidate type is not Expr.scope. *)
let _ = Policy.if_ Expr.(ge (field n) (int 0L)) Policy.id Policy.id
