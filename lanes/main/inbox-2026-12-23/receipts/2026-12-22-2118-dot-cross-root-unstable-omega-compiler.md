# CROSS-ROOT: recursive executable clause for unstable isolated omega-pointers

**Lean checked, absolute inbox path, exit 0:** `DotCrossRootUnstableOmegaCompiler.lean` (dependencies Moves, Repeat, Simple). The rank formula has been implemented, not left as a conditional comparison.

`omegaNew` reads an omega-pointer directly from raw rows, tests isolation and finite noMOK, recursively names the ordinary body, and if needed names its canonical completion. It computes the exact maximum of the body's name and the omega-multiple of the canonical body's name using the existing arithmetic/comparator (or ordinary omega-multiple in the Clear case). `omegaNew_sound` verifies every returned name on valid ranked inputs below H. Both required inputs are ranked below H in the non-Clear case, not extra assumptions.

`supply` and `nameUnstable` add this operation at every finite nesting depth, with the preceding general joint translator retained. The compiler is executable (no noncomputable search, no semantic ordinal at runtime). `nameUnstable_total` proves eventual success on every member of the joint closure of the recursively extended classes Level d, under the same rank<H promise as the original cross-root translator. Arbitrarily nested unstable isolated omega-pointers may occur over otherwise described tapes, inside unary moves or isolated sums. Existing closure is retained at Level 0.

This closes the isolated-unstable omega-pointer constructor gap; genuinely non-isolated bodies and the other prime transient shapes are not covered. Actual runtime benchmark of one unstable witness follows. Separately, a tightly bounded diagnostic search of pure-prefix bodies with one/two pointers and one five-entry terminal M (owners 6–11; 29,109 candidates, of which 1,404 had an unstable terminal M and both unary-to-Clear rank codes) found no disagreement of leading exponents. That scan is only a Python port, not a proof of the ordinary formula globally, and not needed for the new compiler.

## Axioms
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaCompiler.omegaNew_sound' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaCompiler.supply_sound' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaCompiler.supply_settles' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaCompiler.nameUnstable_total' depends on axioms: [propext,
