(lang dune 3.11)

(name policy_algebra)

(generate_opam_files true)

(authors "FFS Advanced Computing")

(package
 (name policy_algebra)
 (synopsis "Typed, compositional algebra of reusable decision policies")
 (description
  "Research prototype: symbolic, inspectable decision policies with a pure reference interpreter.")
 (depends
  (ocaml
   (>= 5.3))
  (dune
   (>= 3.11))
  (alcotest
   (and
    :with-test
    (>= 1.10)))
  (qcheck-core
   (and
    :with-test
    (>= 0.91)))
  (qcheck-alcotest
   (and
    :with-test
    (>= 0.91)))
  (yojson
   (and
    :with-test
    (>= 2.0)))
  (ocamlformat
   (and
    :with-dev-setup
    (= 0.30.0)))))
