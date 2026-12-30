(** Run-time auditing of adapter contracts: a debug mode
    ([docs/feature-contracts.md], ADR 0013).

    The library assumes adapter code keeps promises it cannot check statically:
    feature getters are pure, values respect their declared range and
    missingness, memory accessors are lawful lenses. An audit observes those
    promises while a policy runs and records every broken one.

    {b Detection, not proof.} Each audited read calls the getter twice on the
    same input and compares. A getter that depends on a clock or a counter is
    caught when the two calls differ; one that depends on hidden state that did
    not change between the calls is not. A clean audit is evidence, never a
    proof of purity. Audited getters run twice, so audit is for tests and
    debugging, not production.

    The log is mutable: it is the one deliberately impure part of the library,
    kept outside evaluation. *)

type log

val create : unit -> log

val violations : log -> Error.t list
(** {!Error.Contract_violation}s found so far, each reported once, in the order
    found. *)

val clear : log -> unit

val candidate :
  log ->
  Registry.t ->
  ?id:('c -> string) ->
  ('s, 'c, 'a) Feature.t ->
  ('s, 'c, 'a) Feature.t
(** The same feature, audited: each read calls the getter twice and records a
    violation if the answers differ, if the value is missing but the contract
    says [Never_missing], or if an integer is outside the contract's range. The
    first answer is returned, so results are unchanged. [id] names candidates in
    violations. An unregistered feature is audited for determinism only. *)

val snapshot :
  log -> Registry.t -> ('s, 'a) Feature.snapshot -> ('s, 'a) Feature.snapshot

val lenses :
  registers:'m Memory.register list ->
  tables:('m Memory.table * string list) list ->
  'm ->
  int64 ->
  int64 ->
  Error.t list
(** [lenses ~registers ~tables m v w] tests the lens laws at memory [m] for
    every register and every listed table entry, writing values [v] and [w]
    ([v <> w]):
    - read after write: [get (set m c v) c = v];
    - independence: [set m c v] changes no other listed cell;
    - last write wins: [set (set m c v) c w] reads like [set m c w] on every
      listed cell.

    Violations name the cell, e.g. ["memory.t[x]"]. Like the getter audit, it
    can find a broken accessor and cannot prove a correct one. *)
