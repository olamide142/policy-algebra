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
let first = Take 1
let best keys = Best keys
let greedy_pack ~cost ~budget = Greedy_pack { cost; budget }
