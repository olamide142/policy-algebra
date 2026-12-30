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

(* A rewrite packaged so it can be passed around while staying polymorphic
   in the policy's types (a rank-2 polymorphic record field). *)
type mapper = { f : 's 'a 'b. ('s, 'a, 'b) Policy.t -> ('s, 'a, 'b) Policy.t }

(* Apply a rewrite to the sub-policies of [if_] and [both], which are
   independent pipelines of their own. Every other constructor is a leaf
   here; [Then] is handled by each rewrite itself. *)
let descend : type s a b. mapper -> (s, a, b) Policy.t -> (s, a, b) Policy.t =
 fun m -> function
  | If (c, p, q) -> if_ c (m.f p) (m.f q)
  | Both (p, q) -> both (m.f p) (m.f q)
  | p -> p

let rec fold_conditions : type s a b. (s, a, b) Policy.t -> (s, a, b) Policy.t =
  function
  | If (Expr.Bool true, p, _) -> fold_conditions p
  | If (Expr.Bool false, _, q) -> fold_conditions q
  | Then (p, q) -> then_ (fold_conditions p) (fold_conditions q)
  | p -> descend { f = fold_conditions } p

let rec right_associate : type s a b. (s, a, b) Policy.t -> (s, a, b) Policy.t =
  function
  | Then (Then (p, q), r) -> right_associate (then_ p (then_ q r))
  | Then (p, q) -> then_ (right_associate p) (right_associate q)
  | p -> descend { f = right_associate } p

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
  | p -> descend { f = eliminate_id } p

let rec drop_true_filters : type s a b. (s, a, b) Policy.t -> (s, a, b) Policy.t
    = function
  | Filter (Expr.Bool true) -> id
  | Then (p, q) -> then_ (drop_true_filters p) (drop_true_filters q)
  | p -> descend { f = drop_true_filters } p

(* Fusion interleaves the two predicates' feature reads (p(x1), q(x1),
   p(x2), ... instead of p(x1), p(x2), ..., q(x1), ...). That is only sound
   when every feature read is pure (ADR 0017): a getter with unknown effects
   could observe the new order. So unknown dependencies block fusion. *)
let pure e =
  List.for_all
    (fun (_, (d : Feature.dependency)) -> d.purity = Feature.Pure)
    (Expr.dependencies e)

(* After fusing two filters, recurse on the result, so runs of three or more
   adjacent filters collapse into one. *)
let rec fuse_filters : type s a b. (s, a, b) Policy.t -> (s, a, b) Policy.t =
  function
  | Then (Filter p, Then (Filter q, rest)) when pure p && pure q ->
      fuse_filters (then_ (filter (Expr.and_ p q)) rest)
  | Then (Filter p, Filter q) when pure p && pure q -> filter (Expr.and_ p q)
  | Then (p, q) -> then_ (fuse_filters p) (fuse_filters q)
  | p -> descend { f = fuse_filters } p

let rec rank_take1_to_best : type s a b.
    (s, a, b) Policy.t -> (s, a, b) Policy.t = function
  | Then (Rank keys, Take 1) -> best keys
  | Then (Rank keys, Then (Take 1, rest)) ->
      then_ (best keys) (rank_take1_to_best rest)
  | Then (p, q) -> then_ (rank_take1_to_best p) (rank_take1_to_best q)
  | p -> descend { f = rank_take1_to_best } p

(* Order matters. Constant conditions are folded first, because replacing an
   [if_] by a branch can nest a chain on the left. Then right-association, so
   adjacent stages are visible; [drop_true_filters] before [eliminate_id],
   because it creates [Id]s; fusion before [rank_take1_to_best], which needs
   no filters between [Rank] and [Take]. *)
type preserve = Exact | Decision_and_success

(* Filter fusion is the only rewrite here that preserves less than exact
   equivalence (it can change the first error), so the strength requested
   decides whether it runs. *)
let simplify ~preserve p =
  let fuse =
    match preserve with Exact -> Fun.id | Decision_and_success -> fuse_filters
  in
  p |> fold_conditions |> right_associate |> drop_true_filters |> eliminate_id
  |> fuse |> rank_take1_to_best
