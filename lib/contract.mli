(** Feature contracts ([docs/feature-contracts.md], ADR 0013).

    A contract states what an adapter promises about a feature, beyond its type
    and unit: where the value comes from, whether it can be missing, whether it
    is a function of the snapshot, how old it may be, its range, and which
    features it is derived from. Contracts are collected in a {!Registry} and
    used by static checks; {!Audit} tests some of the promises at run time. A
    contract is a declaration: the library cannot prove an adapter keeps it. *)

type missing =
  | Never_missing  (** The getter always returns a value. *)
  | May_be_missing
      (** The getter may return [None]; evaluation then fails with
          {!Error.Missing_feature} (values are never defaulted). *)

type determinism =
  | Deterministic
      (** A function of the snapshot (and candidate): same inputs, same value.
          Required for any feature a policy uses. *)
  | Volatile of string
      (** Not a function of the snapshot, e.g. a clock or a live counter. The
          reason is shown in errors. Policies may not use it: capture the value
          in the snapshot and declare that feature instead. *)

type t = private {
  id : Feature.Id.t;
  description : string;
  source : string;
      (** Where the data comes from, e.g. ["orders_db"]; [""] if derived. *)
  missing : missing;
  determinism : determinism;
  max_age : int64 option;
      (** The oldest a value may be, in the adapter's clock units. *)
  range : (int64 * int64) option;
      (** Inclusive bounds on an integer feature's value. *)
  derived_from : string list;
      (** Names (["namespace.name"]) of the features this one is computed from.
      *)
}

val make :
  ?description:string ->
  ?source:string ->
  ?missing:missing ->
  ?determinism:determinism ->
  ?max_age:int64 ->
  ?range:int64 * int64 ->
  ?derived_from:string list ->
  Feature.Id.t ->
  t
(** Defaults: no description or source, [May_be_missing] (the conservative
    choice for analysis), [Deterministic], no age bound, no range, not derived.
*)

val candidate :
  ?description:string ->
  ?source:string ->
  ?missing:missing ->
  ?determinism:determinism ->
  ?max_age:int64 ->
  ?range:int64 * int64 ->
  ?derived_from:string list ->
  ('s, 'c, 'a) Feature.t ->
  t
(** [make] with the feature's identity. *)

val snapshot :
  ?description:string ->
  ?source:string ->
  ?missing:missing ->
  ?determinism:determinism ->
  ?max_age:int64 ->
  ?range:int64 * int64 ->
  ?derived_from:string list ->
  ('s, 'a) Feature.snapshot ->
  t

val name : t -> string
(** ["namespace.name"]. *)

val to_string : t -> string
