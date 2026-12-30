(** Stateful policies: decide, observe, transition (README section 3.3).

    One step computes [(y_t, m_{t+1})] from snapshot [s_t], candidates [x_t] and
    memory [m_t]:
    + decide: evaluate [decide], an ordinary policy, over [Env.before s_t m_t];
    + observe: summarize the decision as an {!Outcome.t};
    + transition: compute the next memory from [Env.after env outcome].

    The step is pure. The new memory is a {e proposal}: whether to keep it is
    the caller's decision (a runtime may discard it if the decision is not
    committed). {!simulate} is a reference simulator that commits every step.

    {b Events} (ADR 0008). Some state changes are caused by something other than
    the policy's decision. For example, a cache's access history changes on
    every access, while the policy only decides evictions. Such events are
    applied with {!react}: the [on_event] transition runs with the event's
    candidates as the outcome's selection, so [set_each] writes once per
    involved candidate, and [Env.was_selected] means "involved in the event". No
    decision is evaluated. *)

type ('s, 'm, 'c, 'b) t = private {
  decide : (('s, 'm, 'c) Env.t, 'c Candidate_set.t, 'b) Policy.t;
  observe : 'b -> 'c Outcome.t;
  transition : ('s, 'm, 'c) Transition.t;
  on_event : ('s, 'm, 'c) Transition.t;
}

val make :
  decide:(('s, 'm, 'c) Env.t, 'c Candidate_set.t, 'b) Policy.t ->
  observe:('b -> 'c Outcome.t) ->
  transition:('s, 'm, 'c) Transition.t ->
  ('s, 'm, 'c, 'b) t
(** [observe] should be one of the {!Outcome} summarizers. The event transition
    is {!Transition.unchanged}; set it with {!on_event}. *)

val on_event :
  ('s, 'm, 'c) Transition.t -> ('s, 'm, 'c, 'b) t -> ('s, 'm, 'c, 'b) t
(** [on_event t p] is [p] with event transition [t] (replacing any). *)

val to_string : ('s, 'm, 'c, 'b) t -> string

type ('s, 'm, 'c, 'b) checked

val check :
  ('s, 'm, 'c, 'b) t -> (('s, 'm, 'c, 'b) checked, Error.t list) result
(** Every error of {!Check.policy} on [decide] and of {!Transition.check} on
    both transitions, plus:
    - feature conflicts across all three;
    - {!Error.Outcome_read_in_decision} for each outcome feature the decision
      reads;
    - {!Error.Reserved_namespace} for a feature in ["memory"] or ["outcome"] not
      built by {!Env};
    - {!Error.Output_unit_mismatch} when an {!Env.output} read declares a unit
      other than the decision's output unit ({!Check.output_measure}), or the
      decision has none (ADR 0018);
    - {!Error.Schema_conflict} for two distinct schemas with one name. *)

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

val react :
  ('s, 'm, 'c, 'b) checked ->
  memory:'m ->
  's ->
  'c Candidate_set.t ->
  ('m, Error.t) result
(** [react c ~memory s events] applies [on_event] for the events (candidates
    involved, in order), against [memory] and snapshot [s]. Same simultaneous
    semantics and errors as a decision's transition. *)

(** {1 Pure policies as stateful ones} *)

val of_pure :
  observe:('b -> 'c Outcome.t) ->
  ('s, 'c Candidate_set.t, 'b) Policy.t ->
  ('s, 'm, 'c, 'b) t
(** A pure policy embedded in the stateful setting: it reads the snapshot only
    ({!Policy.map_snapshot}), and its transitions are [unchanged]. It reads and
    writes no memory, so it is non-interfering with every other policy (law P4).
*)

(** {1 Static analysis}

    Memory cells, as in {!Transition.reads}: over-approximations at cell-name
    granularity. *)

val reads : ('s, 'm, 'c, 'b) t -> Cell.footprint
(** Memory locations read by the decision, the transition or the event
    transition ({!Env.footprint}): [Unbounded] if any of them reads a feature
    with unknown dependencies, such as an unclassified getter over the
    environment. *)

val writes : ('s, 'm, 'c, 'b) t -> Cell.location list
(** Locations written by the transition or the event transition. Sorted, unique.
*)

val write_footprint : ('s, 'm, 'c, 'b) t -> Cell.footprint

val schemas : ('s, 'm, 'c, 'b) t -> Cell.schema list
(** Schemas of the locations it reads (when known) and writes. *)

val streams : ('s, 'm, 'c, 'b) t -> string list
(** Random streams drawn from anywhere in the policy. Sorted, unique. *)

val policy_of : ('s, 'm, 'c, 'b) checked -> ('s, 'm, 'c, 'b) t
(** The policy a checked policy was built from. *)

(** {1 Deltas}

    Used by {!Compose}. *)

val step_delta :
  ('s, 'm, 'c, 'b) checked ->
  memory:'m ->
  's ->
  'c Candidate_set.t ->
  ('b * 'm Transition.delta, Error.t) result
(** The decision and the delta of its transition, uncommitted. [step] is this
    followed by {!Transition.commit}. *)

val react_delta :
  ('s, 'm, 'c, 'b) checked ->
  memory:'m ->
  's ->
  'c Candidate_set.t ->
  ('m Transition.delta, Error.t) result
