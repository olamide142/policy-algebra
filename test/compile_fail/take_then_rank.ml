(* expect: Error: This expression has type *)
(* README 10.3: take produces a Selection.t; rank consumes a Candidate_set.t. *)
let _ = Policy.(rank [] >>> take 1 >>> rank [ asc (Expr.field n) ])
