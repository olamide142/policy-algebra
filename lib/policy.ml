(* Typed, symbolic decision policies. See policy.mli.

   The type parameters are (snapshot, input, output). [Then] composes only
   when the first policy's output type is the second's input type, which is
   how shape errors become type errors. Collection types appear in the
   indices, which is why they are declared injective ([type !'c t]): the
   compiler must be able to conclude ['c = 'd] from
   ['c Candidate_set.t = 'd Candidate_set.t]. *)

type direction = Ranked.direction = Asc | Desc

(* Every key is a rational expression; an integer key is wrapped with
   [Expr.Rat.of_int], which prints as the integer itself (ADR 0022). *)
type ('s, 'c) key = { direction : direction; expr : ('s, 'c, Value.Q.t) Expr.t }

(* Which candidates of a collection an aggregate ranges over: every
    candidate of a set or ranking, the selected ones of a selection, the
    packed ones of an allocation. The witness also tells the type checker
    the collection's candidate type. *)
type (_, _) members =
  | Of_set : ('c Candidate_set.t, 'c) members
  | Of_ranked : ('c Ranked.t, 'c) members
  | Of_selection : ('c Selection.t, 'c) members
  | Of_allocation : ('c Allocation.t, 'c) members
  | Of_packing : ('c Packing.t, 'c) members

(* An aggregate of the members (ADR 0010). [Min_or] and [Max_or] give
    their context expression for an empty collection. *)
type ('s, 'c) aggregate =
  | Count
  | Sum of ('s, 'c, int64) Expr.t
  | Min_or of ('s, 'c, int64) Expr.t * ('s, int64) Expr.ctx
  | Max_or of ('s, 'c, int64) Expr.t * ('s, int64) Expr.ctx

(* One resource of a multi-resource packing: its name, each candidate's
   cost in it, and its budget (a context expression). *)
type ('s, 'c) resource = {
  resource : string;
  demand : ('s, 'c, int64) Expr.t;
  limit : ('s, int64) Expr.ctx;
}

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
  | Pack : ('s, 'c) resource list -> ('s, 'c Ranked.t, 'c Packing.t) t
  | If : ('s, bool) Expr.ctx * ('s, 'a, 'b) t * ('s, 'a, 'b) t -> ('s, 'a, 'b) t
  | Both : ('s, 'a, 'b) t * ('s, 'a, 'c) t -> ('s, 'a, 'b * 'c) t
  | Fst : ('s, 'a * 'b, 'a) t
  | Snd : ('s, 'a * 'b, 'b) t
  | Guard :
      ('s, 'c, bool) Expr.t
      -> ('s, 'c Selection.t, 'c Selection.t Verdict.t) t
  | Accept : ('s, 'a, 'a Verdict.t) t
  | Reject : string -> ('s, 'a, 'b Verdict.t) t
  | Compute : ('s, int64) Expr.ctx -> ('s, 'a, int64) t
  | Aggregate : ('a, 'c) members * ('s, 'c) aggregate -> ('s, 'a, int64) t
  | Require :
      ('a, 'c) members * ('s, 'c) aggregate * Expr.cmp * ('s, int64) Expr.ctx
      -> ('s, 'a, 'a Verdict.t) t

let id = Id
let then_ p q = Then (p, q)
let ( >>> ) = then_
let filter p = Filter p
let asc e = { direction = Asc; expr = Expr.Rat.of_int e }
let desc e = { direction = Desc; expr = Expr.Rat.of_int e }
let asc_rat expr = { direction = Asc; expr }
let desc_rat expr = { direction = Desc; expr }
let rank keys = Rank keys
let take k = Take k

(* [first] is written as a constructor application, not [take 1], on purpose:
   a constructor applied to a value is generalizable under OCaml's value
   restriction, so [first] stays polymorphic in the candidate type. *)
let first = Take 1
let best keys = Best keys
let greedy_pack ~cost ~budget = Greedy_pack { cost; budget }

let resource name ~cost ~budget =
  { resource = name; demand = cost; limit = budget }

let pack rs = Pack rs
let if_ c p q = If (c, p, q)
let both p q = Both (p, q)
let fst_ = Fst
let snd_ = Snd

(* Partition is derived, not primitive: a product of two filters. *)
let partition p = Both (Filter p, Filter (Expr.not_ p))
let guard p = Guard p
let accept = Accept
let reject reason = Reject reason
let compute e = Compute e
let count m = Aggregate (m, Count)
let sum m e = Aggregate (m, Sum e)
let min_of m e ~if_empty = Aggregate (m, Min_or (e, if_empty))
let max_of m e ~if_empty = Aggregate (m, Max_or (e, if_empty))
let require m agg op k = Require (m, agg, op, k)

(* Rebuild every node with its expressions reading from a larger context.
   Structure, keys, counts and reasons are unchanged. *)
let map_key f (k : _ key) =
  { direction = k.direction; expr = Expr.map_features f k.expr }

let map_aggregate : type s u c.
    (s, u) Expr.feature_map -> (s, c) aggregate -> (u, c) aggregate =
 fun f -> function
  | Count -> Count
  | Sum e -> Sum (Expr.map_features f e)
  | Min_or (e, d) -> Min_or (Expr.map_features f e, Expr.map_features f d)
  | Max_or (e, d) -> Max_or (Expr.map_features f e, Expr.map_features f d)

let rec map_features : type s u a b.
    (s, u) Expr.feature_map -> (s, a, b) t -> (u, a, b) t =
 fun f -> function
  | Id -> Id
  | Then (p, q) -> Then (map_features f p, map_features f q)
  | Filter e -> Filter (Expr.map_features f e)
  | Rank keys -> Rank (List.map (map_key f) keys)
  | Take k -> Take k
  | Best keys -> Best (List.map (map_key f) keys)
  | Greedy_pack { cost; budget } ->
      Greedy_pack
        { cost = Expr.map_features f cost; budget = Expr.map_features f budget }
  | Pack rs ->
      Pack
        (List.map
           (fun r ->
             {
               resource = r.resource;
               demand = Expr.map_features f r.demand;
               limit = Expr.map_features f r.limit;
             })
           rs)
  | If (c, p, q) ->
      If (Expr.map_features f c, map_features f p, map_features f q)
  | Both (p, q) -> Both (map_features f p, map_features f q)
  | Fst -> Fst
  | Snd -> Snd
  | Guard e -> Guard (Expr.map_features f e)
  | Accept -> Accept
  | Reject r -> Reject r
  | Compute e -> Compute (Expr.map_features f e)
  | Aggregate (m, agg) -> Aggregate (m, map_aggregate f agg)
  | Require (m, agg, op, k) ->
      Require (m, map_aggregate f agg, op, Expr.map_features f k)

let map_snapshot g p =
  map_features
    {
      Expr.candidate = (fun k -> Feature.contramap g k);
      snapshot = (fun k -> Feature.contramap_snapshot g k);
    }
    p
