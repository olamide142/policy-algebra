# Reproducible verification commands (docs/formal/README.md).
#
#   make -C formal            build every proof, audit axioms, scan for sorry
#   make -C formal conformance SEED=7 COUNT=2000
#                             OCaml generator + Lean checker, one seed
#   make -C formal sweep      conformance over SEEDS (default 1..5)
#
# Needs elan on PATH (the toolchain is pinned in lean-toolchain) and, for
# conformance, the OCaml development environment of the repository root.

SEED ?= 42
COUNT ?= 500
SEEDS ?= 1 2 3 4 5
CASES ?= .lake/conformance

.PHONY: all cache build axioms nosorry conformance sweep clean-cases

all: build axioms nosorry

# Download Mathlib's prebuilt .olean files (pinned by lake-manifest.json).
cache:
	lake exe cache get

build:
	lake build

# Only propext, Classical.choice and Quot.sound may appear; a sorry shows up
# as sorryAx and fails this target.
axioms: build
	lake env lean scripts/CheckAxioms.lean

# A textual scan as well, so a sorry in a file outside the build is caught.
nosorry:
	@if grep -rnwE 'sorry|admit|native_decide' PolicyAlgebra PolicyAlgebra.lean scripts \
	    --include='*.lean' | grep -v 'scripts/CheckAxioms.lean'; then \
	  echo 'found sorry/admit/native_decide'; exit 1; \
	else echo 'no sorry, admit or native_decide'; fi

conformance: build
	mkdir -p $(CASES)
	cd .. && dune build test/conformance/gen.exe
	../_build/default/test/conformance/gen.exe --seed $(SEED) --count $(COUNT) \
	  > $(CASES)/seed-$(SEED).json
	lake env lean --run scripts/Conformance.lean $(CASES)/seed-$(SEED).json

sweep:
	@for s in $(SEEDS); do $(MAKE) --no-print-directory conformance SEED=$$s || exit 1; done

clean-cases:
	rm -rf $(CASES)
