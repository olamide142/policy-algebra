let key_to_string (k : _ Policy.key) =
  Printf.sprintf "%s %s" (Expr.to_string k.expr)
    (match k.direction with Asc -> "asc" | Desc -> "desc")

(* Structural inspection. See inspect.mli. A policy is printed as its
   pipeline stages joined with " >> ". Nested compositions are flattened, so
   different bracketings of the same pipeline print the same way. *)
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
          (Expr.ctx_to_string budget);
      ]

let to_string p = String.concat " >> " (stages p)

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
  | Greedy_pack { cost; budget } ->
      Expr.features cost @ Expr.ctx_features budget

(* Keep the first use of each feature name, in order. *)
let features p =
  List.fold_left
    (fun acc id ->
      if List.exists (Feature.Id.same_name id) acc then acc else acc @ [ id ])
    [] (feature_uses p)
