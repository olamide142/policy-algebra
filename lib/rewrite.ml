(* Law-justified policy transformations. See rewrite.mli for the equivalence
   each preserves, and docs/algebra-laws.md for the proofs.

   Every function has type [(s, a, b) Policy.t -> (s, a, b) Policy.t], so the
   compiler checks that a rewrite preserves the policy's input and output
   types. Patterns such as [Then (Rank keys, Take 1)] type-check only because
   the collection types are injective: from the middle type the compiler
   deduces that both stages refer to the same candidate type.

   The rewrites that look at adjacent stages ([fuse_filters],
   [rank_take1_to_best]) expect a right-associated chain
   [p1 >>> (p2 >>> (...))], which [simplify] produces first. *)

open Policy

let rec right_associate : type s a b. (s, a, b) Policy.t -> (s, a, b) Policy.t =
  function
  | Then (Then (p, q), r) -> right_associate (then_ p (then_ q r))
  | Then (p, q) -> then_ p (right_associate q)
  | p -> p

(* Simplify both sides first, then drop an [Id] on either side. Matching [Id]
   tells the compiler that the two sides' types coincide, so returning the
   other side is well-typed. *)
let rec eliminate_id : type s a b. (s, a, b) Policy.t -> (s, a, b) Policy.t =
  function
  | Then (p, q) -> (
      match (eliminate_id p, eliminate_id q) with
      | Id, q' -> q'
      | p', Id -> p'
      | p', q' -> then_ p' q')
  | p -> p

let rec drop_true_filters : type s a b. (s, a, b) Policy.t -> (s, a, b) Policy.t
    = function
  | Filter (Expr.Bool true) -> id
  | Then (p, q) -> then_ (drop_true_filters p) (drop_true_filters q)
  | p -> p

(* After fusing two filters, recurse on the result, so runs of three or more
   adjacent filters collapse into one. *)
let rec fuse_filters : type s a b. (s, a, b) Policy.t -> (s, a, b) Policy.t =
  function
  | Then (Filter p, Then (Filter q, rest)) ->
      fuse_filters (then_ (filter (Expr.and_ p q)) rest)
  | Then (Filter p, Filter q) -> filter (Expr.and_ p q)
  | Then (p, q) -> then_ p (fuse_filters q)
  | p -> p

let rec rank_take1_to_best : type s a b.
    (s, a, b) Policy.t -> (s, a, b) Policy.t = function
  | Then (Rank keys, Take 1) -> best keys
  | Then (Rank keys, Then (Take 1, rest)) -> then_ (best keys) rest
  | Then (p, q) -> then_ p (rank_take1_to_best q)
  | p -> p

(* Order matters. Right-association first, so adjacent stages are visible;
   [drop_true_filters] before [eliminate_id], because it creates [Id]s;
   fusion before [rank_take1_to_best], which needs no filters between
   [Rank] and [Take]. *)
let simplify p =
  p |> right_associate |> drop_true_filters |> eliminate_id |> fuse_filters
  |> rank_take1_to_best
