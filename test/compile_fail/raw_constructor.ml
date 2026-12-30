(* expect: Cannot create values of the private type *)
(* Policies are private: build them with smart constructors only. *)
let _ = (Policy.Take 1 : (unit, int Ranked.t, int Selection.t) Policy.t)
