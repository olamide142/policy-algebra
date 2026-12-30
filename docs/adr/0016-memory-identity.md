# ADR 0016 — Structured, schema-owned memory identities

Status: accepted (2026-12-30)

## Context
Memory cells were identified by strings: a register by its name, a table entry by `name[key]`. Consequences:
- A register named `t[x]` and entry `x` of table `t` were the same cell: a false `Conflicting_write`, or a missed one.
- Two registers with one name, in unrelated parts of an adapter, were the same cell to the analyses.
- Static read sets were recovered from feature namespaces (`memory.*`), so a user feature in that namespace was taken for a memory read.

## Decision
- `Cell` defines structured identities:
  - a generative `schema` (unique id plus display name);
  - a `location = (schema, kind, name)`;
  - a cell, which is a register location or `(table location, key)`.
  - Equality and order are structural. `Cell.to_string` is for display only.
- Registers and tables are declared in a `Memory.schema`. A schema refuses a second declaration of a name of either kind (`Invalid_argument` at definition time). Schema names may not be empty or contain `.`.
- `Stateful.check` and `Compose.check` reject two distinct schemas with the same name in one policy (`Schema_conflict`), so printed identities stay unambiguous.
- `Error.Conflicting_write` carries a `Cell.t`. Deltas, read footprints and write sets are built from cells and locations.

## Consequences
- Every `Memory.register` and `Memory.table` takes `~schema`. All examples and tests were migrated.
- Regression tests: H1 (`t[x]`), H2 (one name in two schemas), H3 (duplicate declarations), H4 (structural identity on adversarial names).
- Memory feature names are `memory.<schema>.<name>`.
- Schemas are process-local: their unique ids are not stable across runs. A portable IR will need stable schema identities; display names plus the uniqueness check above are the starting point.
