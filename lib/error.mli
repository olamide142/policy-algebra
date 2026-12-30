(** Typed errors.

    An error is an invalid input, configuration or evaluation. A correctly
    evaluated empty result is {b not} an error. *)

type t =
  | Duplicate_id of string
      (** Two candidates in one collection share this identity. *)
  | Missing_feature of { feature : string; candidate : string option }
      (** A required feature was missing. [candidate] is [None] for a snapshot
          feature. *)
  | Negative_cost of { candidate : string; cost : int64 }
      (** A packing cost evaluated to a negative value. *)
  | Negative_budget of int64
      (** A packing budget evaluated to a negative value. *)
  | Invalid_parameter of { node : string; reason : string }
      (** A structurally invalid policy parameter, e.g. a negative count. *)
  | Unit_mismatch of {
      node : string;
      left : Value.Measure.t;
      right : Value.Measure.t;
    }  (** Two operands with incompatible declared units. *)
  | Feature_conflict of { first : Feature.Id.t; second : Feature.Id.t }
      (** One feature name used with two different declared metadata. *)
  | Overflow of { expr : string; candidate : string option }
      (** Checked arithmetic overflowed while evaluating [expr] ([candidate] is
          [None] in a context expression). *)
  | Invalid_bound of { expr : string; candidate : string option; bound : int64 }
      (** A random draw ({!Expr.uniform}) had a bound [<= 0]. *)
  | Division_by_zero of { expr : string; candidate : string option }
      (** A division in [expr] had a zero divisor. *)
  | Stale_snapshot of { proposed : int64; current : int64 }
      (** A proposal was made against an older snapshot version than the current
          authoritative one. *)
  | Unregistered_feature of { feature : string }
      (** A policy uses a feature that the registry does not declare. *)
  | Volatile_feature of { feature : string; reason : string }
      (** A policy uses a feature declared volatile (not a function of the
          snapshot); its value must be captured in the snapshot first. *)
  | Invalid_contract of { feature : string; reason : string }
      (** A feature contract is malformed or inconsistent with the registry. *)
  | Dependency_cycle of string list
      (** Derived features depend on each other in a cycle. *)
  | Stale_feature of { feature : string; age : int64 option; max_age : int64 }
      (** A feature is older than its contract allows ([age] is [None] when the
          adapter reported no age). *)
  | Contract_violation of {
      feature : string;
      candidate : string option;
      reason : string;
    }
      (** An audited value broke its contract ({!Audit}): a getter answered
          differently on the same input, a value was out of its declared range,
          a never-missing feature was missing, or a memory accessor broke the
          lens laws. *)
  | Shared_stream of { stream : string }
      (** Two composed components draw from the same random stream
          ({!Compose.check}). *)
  | Schema_conflict of { schema : string }
      (** Two distinct memory schemas with the same name are used by one policy,
          so its printed cell identities would be ambiguous. *)
  | Reserved_namespace of { feature : string }
      (** A feature in a namespace reserved for library features (["memory"],
          ["outcome"]) was not built by the library. *)
  | Output_unit_mismatch of {
      feature : string;
      declared : Value.Measure.t;
      decided : Value.Measure.t option;
    }
      (** An outcome-output feature declares a unit different from the
          decision's numeric output unit, or the decision's output unit is
          unknown ([decided = None]). *)
  | Conflicting_write of { cell : Cell.t }
      (** One memory cell was written twice in one transition step. *)
  | Outcome_read_in_decision of { feature : string }
      (** A stateful policy's decision reads an outcome feature, which exists
          only after the decision. *)

val equal : t -> t -> bool
val to_string : t -> string
val pp : Format.formatter -> t -> unit
