(** The evaluation environment of a stateful policy.

    A stateful policy decides over [{ snapshot; memory; outcome }]: the domain
    snapshot, the policy-local memory before this step, and, only after the
    decision, its outcome. Keeping them as separate fields keeps policy-local
    memory distinct from authoritative domain state (README section 3.3).

    Everything a policy reads from the environment is a declared feature, so
    stateful decisions are ordinary {!Policy.t} values. Features are built here
    in three namespaces: the domain's own (lifted), ["memory"] and ["outcome"].
    Each is classified exactly (ADR 0017): lifted features read only the domain
    snapshot; memory features read one location; outcome features read one
    outcome field. *)

type ('s, 'm, 'c) t = private {
  snapshot : 's;
  memory : 'm;
  outcome : 'c Outcome.t option;  (** [None] while deciding. *)
}

val before : 's -> 'm -> ('s, 'm, 'c) t
(** The environment for deciding: no outcome yet. *)

val after : ('s, 'm, 'c) t -> 'c Outcome.t -> ('s, 'm, 'c) t
(** The environment for the transition. *)

val with_memory : ('s, 'm, 'c) t -> 'm -> ('s, 'm, 'c) t
(** The same snapshot and outcome over different memory: used by sequential
    composition, where a later part reads an earlier part's writes. *)

(** {1 Domain features} *)

val lift : ('s, 'd, 'a) Feature.t -> (('s, 'm, 'c) t, 'd, 'a) Feature.t
(** The same feature (same identity), read from the environment's snapshot. *)

val lift_snapshot :
  ('s, 'a) Feature.snapshot -> (('s, 'm, 'c) t, 'a) Feature.snapshot

(** {1 Memory features (namespace ["memory"])} *)

val register : 'm Memory.register -> (('s, 'm, 'c) t, int64) Feature.snapshot
(** The register's value before this step. *)

val table :
  'm Memory.table ->
  id:('c -> string) ->
  default:int64 option ->
  (('s, 'm, 'c) t, 'c, int64) Feature.t
(** A candidate's entry before this step. [id] must be the identity function
    used to build the candidate set. A candidate with no entry reads [default];
    with [default = None] it is {!Error.Missing_feature}. The default is an
    explicit part of the declaration; the library never invents one. *)

(** {1 Outcome features (namespace ["outcome"])}

    Readable only by a transition. {!Stateful.check} rejects a decision that
    reads them. They are functions so that each use is polymorphic. *)

val selected_count : unit -> (('s, 'm, 'c) t, int64) Feature.snapshot
val accepted : unit -> (('s, 'm, 'c) t, bool) Feature.snapshot

val output :
  measure:Value.Measure.t -> unit -> (('s, 'm, 'c) t, int64) Feature.snapshot
(** The numeric decision ({!Outcome.of_number}), with its declared unit. Missing
    for any other outcome. *)

val was_selected : id:('c -> string) -> (('s, 'm, 'c) t, 'c, bool) Feature.t
(** Whether this candidate was selected by the decision. *)

(** {1 Dependency analysis}

    ADR 0017. *)

val reserved_namespaces : string list
(** ["memory"] and ["outcome"]: only features built by this module may use them
    ({!Stateful.check} rejects others). *)

val footprint : (Feature.Id.t * Feature.dependency) list -> Cell.footprint
(** The memory locations the given feature reads may touch: [Unbounded] as soon
    as one feature may read [Anything] (an arbitrary getter over the
    environment); otherwise the memory locations read. Sound for every getter
    whose classification is true, which holds by construction for the default
    classification and for every feature built here. *)

val outcome_read : Feature.dependency -> Feature.outcome_field option
(** The outcome field a feature reads, if it is an outcome feature. *)

val is_library_feature : Feature.dependency -> bool
(** A memory or outcome feature built by this module. *)
