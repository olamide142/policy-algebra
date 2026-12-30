type t =
  | Duplicate_id of string
  | Missing_feature of { feature : string; candidate : string option }
  | Negative_cost of { candidate : string; cost : int64 }
  | Negative_budget of int64
  | Invalid_parameter of { node : string; reason : string }
  | Unit_mismatch of {
      node : string;
      left : Value.Measure.t;
      right : Value.Measure.t;
    }
  | Feature_conflict of { first : Feature.Id.t; second : Feature.Id.t }
  | Overflow of { expr : string; candidate : string option }
  | Invalid_bound of { expr : string; candidate : string option; bound : int64 }
  | Division_by_zero of { expr : string; candidate : string option }
  | Stale_snapshot of { proposed : int64; current : int64 }
  | Shared_stream of { stream : string }
  | Conflicting_write of { cell : string }
  | Outcome_read_in_decision of { feature : string }

(* Structural equality is safe here: errors hold only strings, integers and
   feature metadata, never closures. *)
let equal (a : t) (b : t) = a = b

let describe_id (id : Feature.Id.t) =
  Printf.sprintf "%s : %s [%s]" (Feature.Id.to_string id) id.ty
    (Value.Measure.to_string id.measure)

let to_string = function
  | Duplicate_id id -> Printf.sprintf "duplicate candidate id %S" id
  | Missing_feature { feature; candidate = Some c } ->
      Printf.sprintf "missing feature %s for candidate %S" feature c
  | Missing_feature { feature; candidate = None } ->
      Printf.sprintf "missing snapshot feature %s" feature
  | Negative_cost { candidate; cost } ->
      Printf.sprintf "negative cost %Ld for candidate %S" cost candidate
  | Negative_budget b -> Printf.sprintf "negative budget %Ld" b
  | Invalid_parameter { node; reason } ->
      Printf.sprintf "invalid parameter in %s: %s" node reason
  | Unit_mismatch { node; left; right } ->
      Printf.sprintf "unit mismatch in %s: %s vs %s" node
        (Value.Measure.to_string left)
        (Value.Measure.to_string right)
  | Feature_conflict { first; second } ->
      Printf.sprintf "feature declared with conflicting metadata: %s vs %s"
        (describe_id first) (describe_id second)
  | Overflow { expr; candidate = Some c } ->
      Printf.sprintf "integer overflow in %s for candidate %S" expr c
  | Overflow { expr; candidate = None } ->
      Printf.sprintf "integer overflow in %s" expr
  | Invalid_bound { expr; candidate; bound } ->
      Printf.sprintf "random bound %Ld is not positive in %s%s" bound expr
        (match candidate with
        | Some c -> Printf.sprintf " for candidate %S" c
        | None -> "")
  | Division_by_zero { expr; candidate = Some c } ->
      Printf.sprintf "division by zero in %s for candidate %S" expr c
  | Division_by_zero { expr; candidate = None } ->
      Printf.sprintf "division by zero in %s" expr
  | Shared_stream { stream } ->
      Printf.sprintf
        "random stream %S is used by two composed components (their draws \
         would be correlated)"
        stream
  | Conflicting_write { cell } ->
      Printf.sprintf "memory cell %s written twice in one step" cell
  | Outcome_read_in_decision { feature } ->
      Printf.sprintf
        "decision reads outcome feature %s, which exists only after deciding"
        feature
  | Stale_snapshot { proposed; current } ->
      Printf.sprintf
        "stale proposal: made at snapshot version %Ld, current is %Ld" proposed
        current

let pp fmt e = Format.pp_print_string fmt (to_string e)
