let key_to_string (k : _ Policy.key) =
  Printf.sprintf "%s %s" (Expr.to_string k.expr)
    (match k.direction with Asc -> "asc" | Desc -> "desc")

(* Structural inspection. See inspect.mli. A policy is printed as its
   pipeline stages joined with " >> ". Nested compositions are flattened, so
   different bracketings of the same pipeline print the same way. Branches
   of [if] and [both] are printed recursively, so [stages] and [to_string]
   are mutually recursive. *)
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
  | If (c, p, q) -> Expr.features c @ feature_uses p @ feature_uses q
  | Both (p, q) -> feature_uses p @ feature_uses q
  | Fst | Snd | Accept | Reject _ -> []
  | Guard e -> Expr.features e
  | Compute e -> Expr.features e

(* Keep the first use of each feature name, in order. *)
let features p =
  List.fold_left
    (fun acc id ->
      if List.exists (Feature.Id.same_name id) acc then acc else acc @ [ id ])
    [] (feature_uses p)
