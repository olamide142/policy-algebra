let seed =
  match Sys.getenv_opt "QCHECK_SEED" with
  | Some s -> int_of_string s
  | None ->
      Random.self_init ();
      Random.bits ()

let () =
  Printf.printf "QCheck seed: %d (rerun with QCHECK_SEED=%d to reproduce)\n%!"
    seed seed;
  let rand = Random.State.make [| seed |] in
  Alcotest.run "policy_algebra"
    [
      ("primitives", Primitive_tests.tests);
      ("feasibility", Feasibility_tests.tests);
      ("composition", Composition_tests.tests);
      ("properties", List.map (QCheck_alcotest.to_alcotest ~rand) Properties.all);
      ("laws", List.map (QCheck_alcotest.to_alcotest ~rand) Law_properties.all);
      ("counterexamples", Counterexamples.tests);
      ("operators", Operator_tests.tests);
      ("arithmetic", Arith_laws.unit_tests);
      ("arithmetic laws", Arith_laws.properties);
      ("arithmetic examples", Arith_examples.unit_tests);
      ("randomness", Random_tests.unit_tests);
      ("randomness laws", Random_tests.properties);
      ("aggregates", Aggregate_tests.unit_tests);
      ("aggregate laws", Aggregate_tests.properties);
      ("numeric", Numeric_tests.unit_tests);
      ("numeric laws", Numeric_tests.properties);
      ("events", Cache_tests.unit_tests);
      ("event laws", Cache_tests.properties);
      ("arithmetic example laws", Arith_examples.properties);
      ("stateful", Stateful_tests.unit_tests);
      ("composition counterexamples", Stateful_laws.unit_tests);
      ("composition laws", Stateful_laws.properties);
      ("contracts", Contract_tests.unit_tests);
      ("multi-resource packing", Packing_tests.unit_tests);
      ("hardening", Hardening_tests.unit_tests);
      ("hardening properties", Hardening_tests.properties);
      ("pipeline sketch (experimental)", Pipeline_sketch.properties);
      ("rationals and fixed point", Rational_tests.unit_tests);
      ("rational laws", Rational_tests.properties);
      ("range analysis", Analysis_tests.unit_tests);
      ("range analysis properties", Analysis_tests.properties);
      ("multi-resource laws", Packing_tests.properties);
      ("contract properties", Contract_tests.properties);
      ("stateful properties", Stateful_tests.properties);
      ( "operator laws",
        List.map (QCheck_alcotest.to_alcotest ~rand) Operator_laws.all );
    ]
