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
  | Unregistered_feature of { feature : string }
  | Volatile_feature of { feature : string; reason : string }
  | Invalid_contract of { feature : string; reason : string }
  | Dependency_cycle of string list
  | Stale_feature of { feature : string; age : int64 option; max_age : int64 }
  | Contract_violation of {
      feature : string;
      candidate : string option;
      reason : string;
    }
  | Shared_stream of { stream : string }
  | Schema_conflict of { schema : string }
  | Reserved_namespace of { feature : string }
  | Output_unit_mismatch of {
      feature : string;
      declared : Value.Measure.t;
      decided : Value.Measure.t option;
    }
  | Conflicting_write of { cell : Cell.t }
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
  | Unregistered_feature { feature } ->
      Printf.sprintf "feature %s is not registered" feature
  | Volatile_feature { feature; reason } ->
      Printf.sprintf
        "feature %s is volatile (%s): capture its value in the snapshot" feature
        reason
  | Invalid_contract { feature; reason } ->
      Printf.sprintf "contract of %s: %s" feature reason
  | Dependency_cycle names ->
      "derived features form a cycle: " ^ String.concat " -> " names
  | Stale_feature { feature; age = Some age; max_age } ->
      Printf.sprintf "feature %s is %Ld old, more than its maximum age %Ld"
        feature age max_age
  | Stale_feature { feature; age = None; max_age } ->
      Printf.sprintf
        "feature %s has a maximum age of %Ld but its age was not reported"
        feature max_age
  | Contract_violation { feature; candidate; reason } ->
      Printf.sprintf "feature %s%s broke its contract: %s" feature
        (match candidate with Some c -> " for candidate " ^ c | None -> "")
        reason
  | Shared_stream { stream } ->
      Printf.sprintf
        "random stream %S is used by two composed components (their draws \
         would be correlated)"
        stream
  | Schema_conflict { schema } ->
      Printf.sprintf
        "two distinct memory schemas are both named %S in one policy" schema
  | Reserved_namespace { feature } ->
      Printf.sprintf
        "feature %s uses a reserved namespace but was not built by the library"
        feature
  | Output_unit_mismatch { feature; declared; decided = Some d } ->
      Printf.sprintf "%s declares unit %s, but the decision outputs %s" feature
        (Value.Measure.to_string declared)
        (Value.Measure.to_string d)
  | Output_unit_mismatch { feature; declared; decided = None } ->
      Printf.sprintf
        "%s declares unit %s, but the decision's output unit is unknown (it is \
         not a numeric decision)"
        feature
        (Value.Measure.to_string declared)
  | Conflicting_write { cell } ->
      Printf.sprintf "memory cell %s is written twice in one step"
        (Cell.to_string cell)
  | Outcome_read_in_decision { feature } ->
      Printf.sprintf
        "decision reads outcome feature %s, which exists only after deciding"
        feature
  | Stale_snapshot { proposed; current } ->
      Printf.sprintf
        "stale proposal: made at snapshot version %Ld, current is %Ld" proposed
        current

let pp fmt e = Format.pp_print_string fmt (to_string e)
