(* Static validation. See check.mli.

   Inside this module a checked policy is just the policy. The guarantee
   comes from the interface: [checked] is abstract there and [policy] is the
   only function that returns one, so [Eval.run] cannot receive a policy
   that skipped validation. *)
type ('s, 'a, 'b) checked = ('s, 'a, 'b) Policy.t

(* Units clash only when both sides declare one and they differ. A [None]
   side (literal or Boolean) is compatible with anything. The same rule
   applies to comparison and arithmetic operands. *)
let unit_errors ~node left right =
  match (left, right) with
  | Some l, Some r when not (Value.Measure.equal l r) ->
      [ Error.Unit_mismatch { node; left = l; right = r } ]
  | _ -> []

let rec expr_errors : type s c a.
    node:string -> (s, c, a) Expr.t -> Error.t list =
 fun ~node e ->
  match e with
  | Expr.Int _ | Bool _ | Field _ | Snapshot _ -> []
  | Ctx inner -> expr_errors ~node inner
  (* Multiplication and division combine units instead of requiring them to
     agree (Expr.measure), so only the additive operators are checked here. *)
  | Arith ((Mul | Div_floor | Div_ceil), a, b) ->
      expr_errors ~node a @ expr_errors ~node b
  | Arith ((Add | Sub | Min | Max), a, b) ->
      unit_errors
        ~node:(Printf.sprintf "%s: %s" node (Expr.to_string e))
        (Expr.measure a) (Expr.measure b)
      @ expr_errors ~node a @ expr_errors ~node b
  | Cmp (_, a, b) ->
      unit_errors
        ~node:(Printf.sprintf "%s: %s" node (Expr.to_string e))
        (Expr.measure a) (Expr.measure b)
      @ expr_errors ~node a @ expr_errors ~node b
  | And (a, b) -> expr_errors ~node a @ expr_errors ~node b
  | Or (a, b) -> expr_errors ~node a @ expr_errors ~node b
  | Not a -> expr_errors ~node a
  | Uniform { seed; bound; _ } ->
      expr_errors ~node seed @ expr_errors ~node bound
  (* Rationals: the same unit rules as integers (ADR 0022). *)
  | Of_int a -> expr_errors ~node a
  | Round (_, a) -> expr_errors ~node a
  | Rat_arith ((Rmul | Rdiv), a, b) -> expr_errors ~node a @ expr_errors ~node b
  | Rat_arith ((Radd | Rsub | Rmin | Rmax), a, b) ->
      unit_errors
        ~node:(Printf.sprintf "%s: %s" node (Expr.to_string e))
        (Expr.measure a) (Expr.measure b)
      @ expr_errors ~node a @ expr_errors ~node b
  | Rat_cmp (_, a, b) ->
      unit_errors
        ~node:(Printf.sprintf "%s: %s" node (Expr.to_string e))
        (Expr.measure a) (Expr.measure b)
      @ expr_errors ~node a @ expr_errors ~node b
  | Mul_div (_, a, b, c) ->
      expr_errors ~node a @ expr_errors ~node b @ expr_errors ~node c

(* Collects every structural error in the policy rather than stopping at the
   first, so that a user sees all problems at once. *)
(* The unit of an aggregate: a count is unitless; a sum, minimum or maximum
   has its expression's unit. *)
let aggregate_measure : type s c.
    (s, c) Policy.aggregate -> Value.Measure.t option = function
  | Policy.Count -> Some Value.Measure.Unitless
  | Sum e -> Expr.measure e
  | Min_or (e, _) | Max_or (e, _) -> Expr.measure e

let aggregate_errors : type s c.
    node:string -> (s, c) Policy.aggregate -> Error.t list =
 fun ~node -> function
  | Policy.Count -> []
  | Sum e -> expr_errors ~node e
  | Min_or (e, d) | Max_or (e, d) ->
      unit_errors ~node (Expr.measure e) (Expr.measure d)
      @ expr_errors ~node e @ expr_errors ~node d

(* The unit of a policy's numeric output (ADR 0018): a computed value has
   its expression's unit (a bare literal is dimensionless); an aggregate has
   its aggregate's; a composition has its last stage's; a conditional has
   its branches' unit when they agree. [None]: not a numeric decision, or
   unknown. *)
let rec output_measure : type s a b.
    (s, a, b) Policy.t -> Value.Measure.t option = function
  | Policy.Compute e ->
      Some (Option.value ~default:Value.Measure.Unitless (Expr.measure e))
  | Aggregate (_, agg) -> aggregate_measure agg
  | Then (_, q) -> output_measure q
  | If (_, p, q) -> (
      match (output_measure p, output_measure q) with
      | Some a, Some b when Value.Measure.equal a b -> Some a
      | _ -> None)
  | _ -> None

let rec node_errors : type s a b. (s, a, b) Policy.t -> Error.t list = function
  | Policy.Id -> []
  | Then (p, q) -> node_errors p @ node_errors q
  | Filter e -> expr_errors ~node:"filter" e
  | Rank keys ->
      List.concat_map
        (fun (k : _ Policy.key) -> expr_errors ~node:"rank" k.expr)
        keys
  | Take k when k < 0 ->
      [
        Error.Invalid_parameter
          {
            node = "take";
            reason = Printf.sprintf "count must be nonnegative, got %d" k;
          };
      ]
  | Take _ -> []
  | Best keys ->
      List.concat_map
        (fun (k : _ Policy.key) -> expr_errors ~node:"best" k.expr)
        keys
  | Greedy_pack { cost; budget } ->
      let literal =
        match budget with
        | Expr.Int n when Int64.compare n 0L < 0 ->
            [
              Error.Invalid_parameter
                {
                  node = "greedy_pack";
                  reason =
                    Printf.sprintf "budget must be nonnegative, got %Ld" n;
                };
            ]
        | _ -> []
      in
      literal
      @ unit_errors ~node:"greedy_pack" (Expr.measure cost)
          (Expr.measure budget)
      @ expr_errors ~node:"greedy_pack" cost
      @ expr_errors ~node:"greedy_pack" budget
  | Pack rs ->
      let names = List.map (fun (r : _ Policy.resource) -> r.resource) rs in
      let invalid reason =
        [ Error.Invalid_parameter { node = "pack"; reason } ]
      in
      (if rs = [] then invalid "at least one resource is required" else [])
      @ (if
           List.length (List.sort_uniq String.compare names)
           <> List.length names
         then invalid "resource names must be distinct"
         else [])
      @ List.concat_map
          (fun (r : _ Policy.resource) ->
            let node = "pack " ^ r.resource in
            (match r.limit with
              | Expr.Int n when Int64.compare n 0L < 0 ->
                  [
                    Error.Invalid_parameter
                      {
                        node;
                        reason =
                          Printf.sprintf "budget must be nonnegative, got %Ld" n;
                      };
                  ]
              | _ -> [])
            @ unit_errors ~node (Expr.measure r.demand) (Expr.measure r.limit)
            @ expr_errors ~node r.demand @ expr_errors ~node r.limit)
          rs
  | If (c, p, q) ->
      (* Both branches of a numeric decision must output the same unit. *)
      expr_errors ~node:"if" c
      @ (match (output_measure p, output_measure q) with
        | Some a, Some b ->
            unit_errors ~node:"if branches (output unit)" (Some a) (Some b)
        | _ -> [])
      @ node_errors p @ node_errors q
  | Both (p, q) -> node_errors p @ node_errors q
  | Guard e -> expr_errors ~node:"guard" e
  | Compute e -> expr_errors ~node:"compute" e
  | Aggregate (m, agg) ->
      aggregate_errors ~node:(Inspect.aggregate_to_string m agg) agg
  | Require (m, agg, _, k) ->
      let node = "require " ^ Inspect.aggregate_to_string m agg in
      aggregate_errors ~node agg
      @ unit_errors ~node (aggregate_measure agg) (Expr.measure k)
      @ expr_errors ~node k
  | Fst | Snd | Accept | Reject _ -> []

(* One error per conflicting pair: [seen] keeps the first declaration of each
   name; a later use with the same name but different metadata is reported
   against it, once. *)
let conflicts uses =
  let rec go seen errs = function
    | [] -> List.rev errs
    | (id : Feature.Id.t) :: rest -> (
        match List.find_opt (Feature.Id.same_name id) seen with
        | None -> go (id :: seen) errs rest
        | Some first when Feature.Id.equal first id -> go seen errs rest
        | Some first ->
            let err = Error.Feature_conflict { first; second = id } in
            if List.exists (Error.equal err) errs then go seen errs rest
            else go seen (err :: errs) rest)
  in
  go [] [] uses

let policy p =
  match node_errors p @ conflicts (Inspect.feature_uses p) with
  | [] -> Ok p
  | errs -> Error errs

let policy_of c = c
let expr = expr_errors
let units = unit_errors
let feature_conflicts = conflicts

(* Distinct schemas (by identity) sharing a name, each name reported once. *)
let schema_conflicts (schemas : Cell.schema list) =
  let distinct =
    List.fold_left
      (fun acc s ->
        if List.exists (Cell.equal_schema s) acc then acc else acc @ [ s ])
      [] schemas
  in
  let names = List.map (fun (s : Cell.schema) -> s.name) distinct in
  List.sort_uniq String.compare
    (List.filter
       (fun n -> List.length (List.filter (String.equal n) names) > 1)
       names)
  |> List.map (fun schema -> Error.Schema_conflict { schema })
