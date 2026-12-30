(** A registry of feature contracts, and the static checks that use it
    ([docs/feature-contracts.md], ADR 0013).

    Library-internal features (namespaces ["memory"] and ["outcome"], see
    {!Env}) are described by {!Memory} and {!Outcome} and are never registered;
    the checks skip them. *)

type t

val empty : t

val add : Contract.t -> t -> (t, Error.t) result
(** {!Error.Invalid_contract} if a contract with the same name is already
    registered. *)

val of_list : Contract.t list -> (t, Error.t list) result
(** Add every contract, then {!validate}. *)

val contracts : t -> Contract.t list
(** In registration order. *)

val find : t -> string -> Contract.t option
(** By ["namespace.name"]. *)

val validate : t -> Error.t list
(** Consistency of the registry itself:
    - a dependency must be registered;
    - dependencies must not form a cycle ({!Error.Dependency_cycle});
    - a feature derived from a volatile feature must be volatile;
    - a feature derived from one that may be missing must itself be declared
      [May_be_missing] (missingness propagates unless the derivation handles it,
      in which case the dependency should say so);
    - a range must have [lo <= hi] and belong to an integer feature. *)

(** {1 Checking uses} *)

val check_features : t -> Feature.Id.t list -> Error.t list
(** For each used feature: {!Error.Unregistered_feature} if it has no contract,
    {!Error.Feature_conflict} if its declared type, unit or scope differ from
    the contract's, {!Error.Volatile_feature} if it is volatile. One error per
    feature name. *)

val check_policy : t -> ('s, 'a, 'b) Policy.t -> Error.t list
val check_stateful : t -> ('s, 'm, 'c, 'b) Stateful.t -> Error.t list

(** {1 Analyses} *)

val partial : t -> Feature.Id.t list -> string list
(** The used features that may be missing. If every contract holds, a policy can
    fail with {!Error.Missing_feature} only for a feature in this list; an empty
    list means it never does. Unregistered features are included (unknown is
    treated as possibly missing). Sorted, unique. *)

val dependencies : t -> Feature.Id.t list -> string list
(** The used features and, transitively, everything they are derived from.
    Sorted, unique. *)

val sources : t -> Feature.Id.t list -> string list
(** The data sources the used features ultimately come from: the [source] of
    every feature in {!dependencies} that declares one. Sorted, unique. *)

val check_freshness :
  t -> age:(Feature.Id.t -> int64 option) -> Feature.Id.t list -> Error.t list
(** For each used feature with a [max_age]: {!Error.Stale_feature} if its age,
    as reported by the adapter, exceeds it or is not reported. This is a
    run-time check on the inputs of one evaluation, to be made before it. *)
