(* expect: compiles. Positive control: proves the harness can see the library. *)
let _ =
  Policy.(
    filter Expr.(ge (field n) (int 0L))
    >>> rank [ asc (Expr.field n) ]
    >>> take 1)

let _ =
  Policy.(
    rank [ asc (Expr.field n) ]
    >>> greedy_pack ~cost:(Expr.field n) ~budget:(Expr.ctx_int 5L))

let _ =
  Policy.(
    if_
      Expr.(ge (snapshot cap_snapshot) (int 1L))
      (rank [] >>> first >>> accept)
      (reject "full"))

let _ =
  Policy.(
    partition Expr.(ge (field n) (int 0L))
    >>> fst_ >>> rank [] >>> first >>> guard Expr.true_)
