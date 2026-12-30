(** Static validation of a policy before evaluation.

    {!policy} reports every problem it finds, not just the first:
    - a negative [take] count;
    - a negative literal [greedy_pack] budget;
    - comparison operands, or a packing cost and budget, with different declared
      units;
    - one feature name used with different declared metadata.

    {!Eval} accepts only a checked policy, so an unchecked policy cannot be
    evaluated. Checks that depend on data (a negative evaluated cost, a missing
    feature) happen during evaluation. *)

type ('s, 'a, 'b) checked

val policy :
  ('s, 'a, 'b) Policy.t -> (('s, 'a, 'b) checked, Error.t list) result

val policy_of : ('s, 'a, 'b) checked -> ('s, 'a, 'b) Policy.t

(** {1 Building blocks}

    Used by {!Transition} and {!Stateful} so that every symbolic part of a
    policy is validated by the same rules. *)

val expr : node:string -> ('s, 'c, 'a) Expr.t -> Error.t list
(** Unit errors inside an expression. *)

val units :
  node:string ->
  Value.Measure.t option ->
  Value.Measure.t option ->
  Error.t list
(** [Unit_mismatch] if both units are declared and differ. *)

val feature_conflicts : Feature.Id.t list -> Error.t list
(** One [Feature_conflict] per name used with different metadata. *)

val schema_conflicts : Cell.schema list -> Error.t list
(** {!Error.Schema_conflict} for each name shared by distinct schemas. *)

val output_measure : ('s, 'a, 'b) Policy.t -> Value.Measure.t option
(** The unit of a numeric decision's output (ADR 0018): [compute e] has [e]'s
    unit (a bare literal is dimensionless), an aggregate its aggregate's unit,
    [p >>> q] has [q]'s, and [if_ c p q] the branches' common unit ({!policy}
    rejects branches with different output units). [None] when the output is not
    a number or its unit is unknown. *)
