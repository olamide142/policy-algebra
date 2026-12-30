let key_to_string (k : _ Policy.key) =
  Printf.sprintf "%s %s" (Expr.to_string k.expr)
    (match k.direction with Asc -> "asc" | Desc -> "desc")

(* Structural inspection. See inspect.mli. A policy is printed as its
   pipeline stages joined with " >> ". Nested compositions are flattened, so
   different bracketings of the same pipeline print the same way. Branches
   of [if] and [both] are printed recursively, so [stages] and [to_string]
   are mutually recursive. *)
let members_name : type a c. (a, c) Policy.members -> string = function
  | Policy.Of_set -> "set"
  | Of_ranked -> "ranked"
  | Of_selection -> "selected"
  | Of_allocation -> "packed"
  | Of_packing -> "packed"

let aggregate_to_string : type a c s.
    (a, c) Policy.members -> (s, c) Policy.aggregate -> string =
 fun m agg ->
  let on = members_name m in
  match agg with
  | Policy.Count -> Printf.sprintf "count(%s)" on
  | Sum e -> Printf.sprintf "sum(%s, %s)" on (Expr.to_string e)
  | Min_or (e, d) ->
      Printf.sprintf "min(%s, %s, else %s)" on (Expr.to_string e)
        (Expr.to_string d)
  | Max_or (e, d) ->
      Printf.sprintf "max(%s, %s, else %s)" on (Expr.to_string e)
        (Expr.to_string d)

let aggregate_features : type s c. (s, c) Policy.aggregate -> Feature.Id.t list
    = function
  | Policy.Count -> []
  | Sum e -> Expr.features e
  | Min_or (e, d) | Max_or (e, d) -> Expr.features e @ Expr.features d

let rec stages : type s a b. (s, a, b) Policy.t -> string list = function
  | Policy.Id -> [ "id" ]
  | Then (p, q) -> stages p @ stages q
  | Filter e -> [ Printf.sprintf "filter(%s)" (Expr.to_string e) ]
  | Rank keys ->
      [
        Printf.sprintf "rank(%s)"
          (String.concat ", " (List.map key_to_string keys));
      ]
  | Take k -> [ Printf.sprintf "take(%d)" k ]
  | Best keys ->
      [
        Printf.sprintf "best(%s)"
          (String.concat ", " (List.map key_to_string keys));
      ]
  | Greedy_pack { cost; budget } ->
      [
        Printf.sprintf "greedy_pack(cost=%s, budget=%s)" (Expr.to_string cost)
          (Expr.to_string budget);
      ]
  | Pack rs ->
      [
        Printf.sprintf "pack(%s)"
          (String.concat ", "
             (List.map
                (fun (r : _ Policy.resource) ->
                  Printf.sprintf "%s: cost=%s, budget=%s" r.resource
                    (Expr.to_string r.demand) (Expr.to_string r.limit))
                rs));
      ]
  | If (c, p, q) ->
      [
        Printf.sprintf "if(%s, %s, %s)" (Expr.to_string c) (to_string p)
          (to_string q);
      ]
  | Both (p, q) -> [ Printf.sprintf "both(%s, %s)" (to_string p) (to_string q) ]
  | Fst -> [ "fst" ]
  | Snd -> [ "snd" ]
  | Guard e -> [ Printf.sprintf "guard(%s)" (Expr.to_string e) ]
  | Accept -> [ "accept" ]
  | Reject reason -> [ Printf.sprintf "reject(%S)" reason ]
  | Compute e -> [ Printf.sprintf "compute(%s)" (Expr.to_string e) ]
  | Aggregate (m, agg) -> [ aggregate_to_string m agg ]
  | Require (m, agg, op, k) ->
      [
        Printf.sprintf "require(%s %s %s)"
          (aggregate_to_string m agg)
          (Expr.cmp_to_string op) (Expr.to_string k);
      ]

and to_string : type s a b. (s, a, b) Policy.t -> string =
 fun p -> String.concat " >> " (stages p)

let rec feature_uses : type s a b. (s, a, b) Policy.t -> Feature.Id.t list =
  function
  | Policy.Id -> []
  | Then (p, q) -> feature_uses p @ feature_uses q
  | Filter e -> Expr.features e
  | Rank keys ->
      List.concat_map (fun (k : _ Policy.key) -> Expr.features k.expr) keys
  | Take _ -> []
  | Best keys ->
      List.concat_map (fun (k : _ Policy.key) -> Expr.features k.expr) keys
  | Greedy_pack { cost; budget } -> Expr.features cost @ Expr.features budget
  | Pack rs ->
      List.concat_map
        (fun (r : _ Policy.resource) ->
          Expr.features r.demand @ Expr.features r.limit)
        rs
  | If (c, p, q) -> Expr.features c @ feature_uses p @ feature_uses q
  | Both (p, q) -> feature_uses p @ feature_uses q
  | Fst | Snd | Accept | Reject _ -> []
  | Guard e -> Expr.features e
  | Compute e -> Expr.features e
  | Aggregate (_, agg) -> aggregate_features agg
  | Require (_, agg, _, k) -> aggregate_features agg @ Expr.features k

(* Keep the first use of each feature name, in order. *)
let features p =
  List.fold_left
    (fun acc id ->
      if List.exists (Feature.Id.same_name id) acc then acc else acc @ [ id ])
    [] (feature_uses p)

let aggregate_streams : type s c. (s, c) Policy.aggregate -> string list =
  function
  | Policy.Count -> []
  | Sum e -> Expr.streams e
  | Min_or (e, d) | Max_or (e, d) -> Expr.streams e @ Expr.streams d

let rec streams : type s a b. (s, a, b) Policy.t -> string list = function
  | Policy.Id | Take _ | Fst | Snd | Accept | Reject _ -> []
  | Then (p, q) -> streams p @ streams q
  | Both (p, q) -> streams p @ streams q
  | Filter e -> Expr.streams e
  | Guard e -> Expr.streams e
  | Compute e -> Expr.streams e
  | Rank keys ->
      List.concat_map (fun (k : _ Policy.key) -> Expr.streams k.expr) keys
  | Best keys ->
      List.concat_map (fun (k : _ Policy.key) -> Expr.streams k.expr) keys
  | Greedy_pack { cost; budget } -> Expr.streams cost @ Expr.streams budget
  | Pack rs ->
      List.concat_map
        (fun (r : _ Policy.resource) ->
          Expr.streams r.demand @ Expr.streams r.limit)
        rs
  | If (c, p, q) -> Expr.streams c @ streams p @ streams q
  | Aggregate (_, agg) -> aggregate_streams agg
  | Require (_, agg, _, k) -> aggregate_streams agg @ Expr.streams k

(* The same traversal as [feature_uses], keeping dependency classes. *)
let aggregate_dependencies : type s c.
    (s, c) Policy.aggregate -> (Feature.Id.t * Feature.dependency) list =
  function
  | Policy.Count -> []
  | Sum e -> Expr.dependencies e
  | Min_or (e, d) | Max_or (e, d) -> Expr.dependencies e @ Expr.dependencies d

let rec dependencies : type s a b.
    (s, a, b) Policy.t -> (Feature.Id.t * Feature.dependency) list = function
  | Policy.Id -> []
  | Then (p, q) -> dependencies p @ dependencies q
  | Filter e -> Expr.dependencies e
  | Rank keys ->
      List.concat_map (fun (k : _ Policy.key) -> Expr.dependencies k.expr) keys
  | Take _ -> []
  | Best keys ->
      List.concat_map (fun (k : _ Policy.key) -> Expr.dependencies k.expr) keys
  | Greedy_pack { cost; budget } ->
      Expr.dependencies cost @ Expr.dependencies budget
  | Pack rs ->
      List.concat_map
        (fun (r : _ Policy.resource) ->
          Expr.dependencies r.demand @ Expr.dependencies r.limit)
        rs
  | If (c, p, q) -> Expr.dependencies c @ dependencies p @ dependencies q
  | Both (p, q) -> dependencies p @ dependencies q
  | Fst | Snd | Accept | Reject _ -> []
  | Guard e -> Expr.dependencies e
  | Compute e -> Expr.dependencies e
  | Aggregate (_, agg) -> aggregate_dependencies agg
  | Require (_, agg, _, k) -> aggregate_dependencies agg @ Expr.dependencies k
