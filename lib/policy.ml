(* Typed, symbolic decision policies. See policy.mli.

   The type parameters are (snapshot, input, output). [Then] composes only
   when the first policy's output type is the second's input type, which is
   how shape errors become type errors. Collection types appear in the
   indices, which is why they are declared injective ([type !'c t]): the
   compiler must be able to conclude ['c = 'd] from
   ['c Candidate_set.t = 'd Candidate_set.t]. *)

type direction = Ranked.direction = Asc | Desc
type ('s, 'c) key = { direction : direction; expr : ('s, 'c, int64) Expr.t }

type ('s, 'a, 'b) t =
  | Id : ('s, 'a, 'a) t
  | Then : ('s, 'a, 'b) t * ('s, 'b, 'c) t -> ('s, 'a, 'c) t
  | Filter :
      ('s, 'c, bool) Expr.t
      -> ('s, 'c Candidate_set.t, 'c Candidate_set.t) t
  | Rank : ('s, 'c) key list -> ('s, 'c Candidate_set.t, 'c Ranked.t) t
  | Take : int -> ('s, 'c Ranked.t, 'c Selection.t) t
  | Best : ('s, 'c) key list -> ('s, 'c Candidate_set.t, 'c Selection.t) t
  | Greedy_pack : {
      cost : ('s, 'c, int64) Expr.t;
      budget : ('s, int64) Expr.ctx;
    }
      -> ('s, 'c Ranked.t, 'c Allocation.t) t

let id = Id
let then_ p q = Then (p, q)
let ( >>> ) = then_
let filter p = Filter p
let asc expr = { direction = Asc; expr }
let desc expr = { direction = Desc; expr }
let rank keys = Rank keys
let take k = Take k

(* [first] is written as a constructor application, not [take 1], on purpose:
   a constructor applied to a value is generalizable under OCaml's value
   restriction, so [first] stays polymorphic in the candidate type. *)
let first = Take 1
let best keys = Best keys
let greedy_pack ~cost ~budget = Greedy_pack { cost; budget }
