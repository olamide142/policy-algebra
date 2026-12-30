open Policy

let rec right_associate : type s a b. (s, a, b) Policy.t -> (s, a, b) Policy.t =
  function
  | Then (Then (p, q), r) -> right_associate (then_ p (then_ q r))
  | Then (p, q) -> then_ p (right_associate q)
  | p -> p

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

let simplify p =
  p |> right_associate |> drop_true_filters |> eliminate_id |> fuse_filters
  |> rank_take1_to_best
