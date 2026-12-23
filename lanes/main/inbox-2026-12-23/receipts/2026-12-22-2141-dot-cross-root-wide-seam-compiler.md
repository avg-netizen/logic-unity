# CROSS-ROOT: exact rank law and modular executable compiler beyond isolation

**Lean-checked at absolute inbox paths, all exit 0:** DotCrossRootWideSeamRank.lean, DotCrossRootWideSeamRepeat.lean and DotCrossRootWideSeamCompiler.lean.

1. `rank_context_wide` is the direct exact rank law: a wide suffix of rank x adds x to the raw prefix rank if the finite noMOK test accepts, otherwise adds x to the canonical prefix rank. Successful first M is unavoidable in the non-Clear case (no-M calls preserve the classification); prefix completion rank is not an artificial hypothesis, as `canonical_prefix_ranked_wide` obtains it from ranked inflation and a non-Clear body. The proof uses arbitrary ranked valid contexts, not stability of the original prefix.
2. `omega_clear_wide` / `omega_not_clear_wide`: exact omega-pointer rank is r·ω in the Clear case and max(c·ω,r) otherwise, with r original body rank and c canonical body rank. `omega_ranked_wide_iff` gives the precise rank-existence condition; `omega_wide_parts` extracts the two ranks when present.
3. `wideOK_iff` is a decidable finite raw-row recognizer for the broader class, exact on valid bodies. `nameWideWith` and `compareWideWith` are executable and have soundness/totality on every finite recursive extended joint closure. They are **parametric in any previously sound, settling clause** (e.g. the latest general mixed-word clause); a fixed old translator is not required. `retains_isolated` proves the previous unstable isolated cases all remain covered at the same nesting depths.

No global rank-existence promise is introduced. Soundness and eventual success use the same below-height promise as the existing joint translator. The expanded WideBody class is strictly broader than the former isolated grammar; verification of a literal non-isolated unstable example and the sharp head-2 transport obstruction follows in the run module.

## Axioms
/tmp/dot-wide-seam-dec22/rank/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeam.flags_nonM' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-seam-dec22/rank/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeam.rank_context_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-seam-dec22/rank/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeam.erase_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-seam-dec22/rank/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeam.canonical_prefix_ranked_wide' depends on axioms: [propext,
/tmp/dot-wide-seam-dec22/repeat/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeam.repeat_stable_rank_wide' depends on axioms: [propext,
/tmp/dot-wide-seam-dec22/repeat/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeam.omega_clear_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-seam-dec22/repeat/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeam.omega_not_clear_wide' depends on axioms: [propext,
/tmp/dot-wide-seam-dec22/repeat/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeam.omega_wide_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-seam-dec22/repeat/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeam.omega_ranked_wide_iff' depends on axioms: [propext,
/tmp/dot-wide-seam-dec22/compiler/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeam.wideOK_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-seam-dec22/compiler/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeamCompiler.omegaNew_sound' depends on axioms: [propext,
/tmp/dot-wide-seam-dec22/compiler/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeamCompiler.extendedSupply_sound' depends on axioms: [propext,
/tmp/dot-wide-seam-dec22/compiler/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeamCompiler.extendedSupply_settles' depends on axioms: [propext,
/tmp/dot-wide-seam-dec22/compiler/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeamCompiler.nameWideWith_total' depends on axioms: [propext,
/tmp/dot-wide-seam-dec22/compiler/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeamCompiler.nameWide_total' depends on axioms: [propext,
/tmp/dot-wide-seam-dec22/compiler/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeamCompiler.retains_isolated' depends on axioms: [propext,
/tmp/dot-wide-seam-dec22/compiler/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeamCompiler.compareWideWith_sound' depends on axioms: [propext,
/tmp/dot-wide-seam-dec22/compiler/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeamCompiler.compareWideWith_total' depends on axioms: [propext,
