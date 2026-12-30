import PolicyAlgebra

/-!
# Axiom audit

Run with `lake env lean scripts/CheckAxioms.lean` (or `make -C formal axioms`).

Every declaration defined in a `PolicyAlgebra.*` module may depend only on
Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`.
A `sorry` shows up as the axiom `sorryAx`, so this check also fails on any
unfinished proof. `native_decide` would show up as `Lean.ofReduceBool` and
fails too.

The ledger theorems (`docs/formal/ledger.md`) are also named explicitly, so a
renamed or deleted theorem fails the check.
-/

open Lean Elab Command

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def checkAxiomsOf (n : Name) : CommandElabM Unit := do
  let axs ← liftCoreM <| collectAxioms n
  for a in axs do
    unless allowedAxioms.contains a do
      throwError "{n} depends on the nonstandard axiom {a}"

/-- Check every declaration from the `PolicyAlgebra` modules. -/
elab "#audit_policy_algebra" : command => do
  let env ← getEnv
  let mut count : Nat := 0
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`PolicyAlgebra).isPrefixOf mod do continue
    if n.isInternal then continue
    checkAxiomsOf n
    count := count + 1
  logInfo m!"audited {count} declarations: only propext, Classical.choice, Quot.sound"

/-- Check that each named ledger theorem exists and uses only standard axioms. -/
elab "#audit_ledger " ids:ident* : command => do
  for id in ids do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    checkAxiomsOf n
  logInfo m!"ledger: {ids.size} theorems present and audited"

#audit_policy_algebra

open PolicyAlgebra PolicyAlgebra.Delta PolicyAlgebra.Ival in
#audit_ledger
  -- M1: deltas (D1–D5)
  d1_union_left d1_union_right d1_override_left d1_override_right d2 d3_assoc d3_comm d4 d5
  -- M1: transitions (L1, L2, T1–T8) and composition (P3)
  l1 l2 t1_all t1_seq_left t1_seq_right t2 t3 t4 t5 t6 t7 t8 p3
  -- M2: integer and fixed-point arithmetic
  compute_eq compute_fits fx2_floor fx2_ceil fx3 roundQ_between roundQ_mono
  wide_mul_bound wide_cross_bound wide_cross_bound_unconditioned
  div_min_int_neg_one div_by_zero_first add_max_one sub_min_one mul_min_neg_one
  -- M2: rationals
  q0 q_invariant q3_lt q3_le q3_cross_fits q4 q4_fits q5a_add q5a_mul q5b_add q5b_mul
  fitsQ_of_small c16 ratio_zero
  -- M3: interval domain (I1–I7)
  mem_join_left mem_meet mem_clip mem_add mem_sub mem_mul mem_div mem_divQ mem_min mem_max
  sfits_width_of_mem
  -- M3: analysis soundness (S1, S2, V1, W1)
  soundI soundB soundQ assumeSound v1_safe v1_safeB v1_safeQ widthI widthB widthQ
  -- Counterexamples
  Examples.c9_seq Examples.c9_all Examples.c9_interferes Examples.c10_seq Examples.c10_all
  Examples.c11_guarded Examples.c11_distributed Examples.l2_flagged Examples.l2_never_fails
  Examples.missing_flagged Examples.missing_fails
  -- M4: pure policy laws
  a1_left a1_right a2 f1 f2 filterC_ok r1 r2 g1 greedy_feasible mr1 mr2 if1 if2 if3 pr1 pr2
  reject_succeeds guard_empty best_empty take_empty cands_rejected run_error_isEval
  -- M4: policy-level analysis (S3, V1) and the two-environment counterexample C18
  s3 v1_policy c18_old_safe c18_fails c18_flagged
  -- M4: node-specific S1 (check elimination) and witness correctness V2
  optI_eq optB_eq optQ_eq assume_le walk_le ov_admissible v2 v2B v2Q
  -- M4: stateful policy laws (P1, P2, P3 for trees, P4–P7)
  p1 p2_seq p2_par stepC_agree stepC_cells p3C p4_footprint p4 p5 p6 p7
  -- M4: memory invariants
  apply_holds delta_good step_good stepC_good reactC_good runEpochs_error runEpochs_holds
  write_in_range rel_counterexample
  -- M4: the random draw meets its contract
  uniform_range seqToPar_foot walk_top assume_top
