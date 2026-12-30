# ADR 0020 — Evidence levels and the assumption ledger

Status: accepted (2026-12-30)

## Context
Laws were described as "proved" and "tested" without distinguishing a complete argument from a sketch, a property test from a unit test, or a checked guarantee from an adapter obligation. Before a portable IR, an optimizer or hardware lowering relies on any law, it must be clear what each law rests on.

## Decision
- Every law in [stateful-semantics.md](../stateful-semantics.md) and [multi-resource.md](../multi-resource.md) is labelled:
  - **Proof:** a complete hand-written argument from stated definitions and assumptions;
  - **Sketch:** the main argument only;
  - **Test:** a property or unit test;
  - **Assumption.**
- Proofs are about the documented mathematical model; that the OCaml code implements the model is tested, not proved.
- **Nothing is machine-checked.** No proof assistant has been used. Documents must not claim formal verification.
- An **assumption ledger** (stateful-semantics §7) lists, for each guarantee, whether it is enforced by types, validation, run-time errors or audit, or is external. Assumptions are numbered:
  - A1: lens laws;
  - A2: true classifications;
  - A3: deterministic getters;
  - A4: feature contracts;
  - A5: `observe` does not rescale;
  - A6: seeds are not adversarial.
- Each law names the assumptions it needs.

## Consequences
- Portable serialization, compiler optimizations and hardware lowering remain out of scope until the laws they would use have at least a proof (not only a sketch or a test), and their assumptions are either enforced or carried into the IR as explicit obligations.
- A natural next step is to mechanize §1–§5 of stateful-semantics, the delta algebra and the transition laws, which are small enough for a proof assistant.
