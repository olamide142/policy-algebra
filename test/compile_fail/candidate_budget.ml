(* expect: Error: This expression has type *)
(* ADR 0002: a packing budget is a snapshot-only context expression; a
   candidate-dependent budget is unrepresentable. *)
let _ =
  Policy.(rank [] >>> greedy_pack ~cost:(Expr.field n) ~budget:(Expr.field n))
