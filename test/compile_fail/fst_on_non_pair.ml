(* expect: is not compatible with type *)
(* Projections apply only to the output of [both]. *)
let _ = Policy.(rank [] >>> fst_)
