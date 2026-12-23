# CROSS-ROOT: full physical seam law for the enlarged low-header class

**Lean-checked, standalone checks exit 0.** DotCrossRootWideSeamComplete.lean and DotCrossRootWideSeamContext.lean follow DotCrossRootWideSeamRows.lean.

Completion preserves WideRow even for odd suitable partial low headers: its old cut index is l−1, every entry from there onward is high, and the inserted chain consists of high names. Both even faces and final odd face put the new cut and first image within that high tail; the original head is unchanged. Later-row shifts preserve the class. This is not a statement about one completion width: it holds for arbitrary inserted-chain length. Exact physical completion naturality for an isolated-on-this-seam suffix holds with **WideBody rather than Shell**.

Canonical completion of any inflation of a WideBody equals inflation of the canonical prefix by the completed same suffix; the wide body is preserved by the completion. Raw case classification also transports, as does every real call across the seam: the same suffix outcome in raw context for non-M calls, and completed context for successful M calls. These proofs require no stabilization of the input prefix and no uniform bound on the row widths. Source/copied rows with partial low headers are handled by the new remap law.

The corresponding rank proof is underway. This establishes the hard transport/closure part of the expanded non-isolated class. The exact remaining obstruction is not arbitrary partial headers, but cuts or images that read across the seam, and the possible head-2 low-header change.

## Axiom checks
/tmp/dot-wide-seam-dec22/complete/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeam.compFace_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-seam-dec22/complete/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeam.compBlock_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-seam-dec22/complete/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeam.completion_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-seam-dec22/context/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeam.canonical_inflate_wide' depends on axioms: [propext,
/tmp/dot-wide-seam-dec22/context/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeam.same_case_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-seam-dec22/context/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSeam.context_step_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
