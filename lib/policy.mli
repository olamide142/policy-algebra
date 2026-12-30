(** Typed, symbolic decision policies.

    [('s, 'a, 'b) t] maps an input of type ['a] to an output of type ['b] under
    snapshot ['s]. The collection types in the indices make ill-shaped
    compositions fail to type-check: [take 1 >>> rank [...]] is rejected because
    {!take} produces a {!Selection.t} and {!rank} consumes a {!Candidate_set.t}.

    Building a policy evaluates nothing. Shape compatibility is static;
    parameter validity (non-negative counts, units, feature metadata) is checked
    by {!Check} before evaluation. The type is [private]: inspect by pattern
    matching, build with the functions below. *)

type direction = Ranked.direction = Asc | Desc

type ('s, 'c) key = private {
  direction : direction;
  expr : ('s, 'c, int64) Expr.t;
}

type ('s, 'a, 'b) t = private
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

val id : ('s, 'a, 'a) t

val then_ : ('s, 'a, 'b) t -> ('s, 'b, 'c) t -> ('s, 'a, 'c) t
(** Left-to-right composition: evaluate the first, feed its result to the
    second. An error in the first stops evaluation. *)

val ( >>> ) : ('s, 'a, 'b) t -> ('s, 'b, 'c) t -> ('s, 'a, 'c) t
(** [( >>> ) = then_]. *)

val filter :
  ('s, 'c, bool) Expr.t -> ('s, 'c Candidate_set.t, 'c Candidate_set.t) t

val asc : ('s, 'c, int64) Expr.t -> ('s, 'c) key
val desc : ('s, 'c, int64) Expr.t -> ('s, 'c) key

val rank : ('s, 'c) key list -> ('s, 'c Candidate_set.t, 'c Ranked.t) t
(** Keys are compared lexicographically; identity ascending is the final,
    implicit tie-break. [rank []] orders by identity. *)

val take : int -> ('s, 'c Ranked.t, 'c Selection.t) t
val first : ('s, 'c Ranked.t, 'c Selection.t) t

val best : ('s, 'c) key list -> ('s, 'c Candidate_set.t, 'c Selection.t) t
(** [best keys] decides exactly as [rank keys >>> take 1], including which error
    is reported, but by a linear scan without sorting. It is the target of
    {!Rewrite.rank_take1_to_best}; the named policies use the reference form
    [rank >>> take 1]. *)

val greedy_pack :
  cost:('s, 'c, int64) Expr.t ->
  budget:('s, int64) Expr.ctx ->
  ('s, 'c Ranked.t, 'c Allocation.t) t
(** The budget is a context expression, evaluated once per evaluation. *)
