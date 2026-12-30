(** Explicit accept / reject outcomes.

    A verdict wraps a decision that has passed or failed an explicit check
    ({!Policy.guard}), or records a deliberate refusal to decide
    ({!Policy.reject}). A rejection is a successful evaluation with a negative
    outcome, not an error: errors are for invalid input. *)

type 'b t =
  | Accepted of 'b
  | Rejected of { reason : string; violations : string list }
      (** [reason] names the guard or rejection. [violations] lists the
          candidates that failed a guard, in selection order; it is empty for a
          constant rejection. *)

val is_accepted : 'b t -> bool
val to_string : ('b -> string) -> 'b t -> string
