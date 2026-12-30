(* expect: Error: This expression has type *)
(* Greedy packing consumes a ranking, not an unordered candidate set. *)
let _ =
  Policy.(
    filter Expr.true_
    >>> greedy_pack ~cost:(Expr.field n) ~budget:(Expr.ctx_int 5L))
