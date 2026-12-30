(** Stateful policies: decide, observe, transition (README section 3.3).

    One step computes [(y_t, m_{t+1})] from snapshot [s_t], candidates [x_t] and
    memory [m_t]:
    + decide: evaluate [decide], an ordinary policy, over [Env.before s_t m_t];
    + observe: summarize the decision as an {!Outcome.t};
    + transition: compute the next memory from [Env.after env outcome].

    The step is pure. The new memory is a {e proposal}: whether to keep it is
    the caller's decision (a runtime may discard it if the decision is not
    committed). {!simulate} is a reference simulator that commits every step. *)

type ('s, 'm, 'c, 'b) t = private {
  decide : (('s, 'm, 'c) Env.t, 'c Candidate_set.t, 'b) Policy.t;
  observe : 'b -> 'c Outcome.t;
  transition : ('s, 'm, 'c) Transition.t;
}

val make :
  decide:(('s, 'm, 'c) Env.t, 'c Candidate_set.t, 'b) Policy.t ->
  observe:('b -> 'c Outcome.t) ->
  transition:('s, 'm, 'c) Transition.t ->
  ('s, 'm, 'c, 'b) t
(** [observe] should be one of the {!Outcome} summarizers. *)

val to_string : ('s, 'm, 'c, 'b) t -> string

type ('s, 'm, 'c, 'b) checked

val check :
  ('s, 'm, 'c, 'b) t -> (('s, 'm, 'c, 'b) checked, Error.t list) result
(** Every error of {!Check.policy} on [decide] and of {!Transition.errors}, plus
    feature conflicts across both, plus {!Error.Outcome_read_in_decision} for
    each outcome feature the decision reads. *)

val step :
  ('s, 'm, 'c, 'b) checked ->
  memory:'m ->
  's ->
  'c Candidate_set.t ->
  ('b * 'm, Error.t) result

val simulate :
  ('s, 'm, 'c, 'b) checked ->
  init:'m ->
  ('s * 'c Candidate_set.t) list ->
  (('b * 'm) list, int * Error.t) result
(** Run the steps in order, committing each step's memory. Returns each step's
    decision and the memory after it, or the index (from 0) and error of the
    first failing step. Deterministic: same inputs, same history. *)
