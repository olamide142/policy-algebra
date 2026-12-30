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
