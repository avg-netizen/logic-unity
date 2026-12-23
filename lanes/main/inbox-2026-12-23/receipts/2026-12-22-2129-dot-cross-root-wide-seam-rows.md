# CROSS-ROOT: low-header seam class preserved by actual remaps and E

New active claim 2125. **Lean-checked, absolute inbox path, exit 0:** DotCrossRootWideSeamRows.lean.

The old Isolated grammar admits only all-high rows or full [0,1,2] low headers. Define WideActive by internal cutLo≥3, high first image, and head≠2; WideRow also admits native roots/limit nodes. This allows partial low headers with head 0 or 1 and arbitrary valid widths. For every valid row in the older grammar WideRow holds. The exact apEntry lemma shows any moved coordinate is high (and unmoved low names remain unchanged); high coordinates remain high. Under a high caller the native header is untouched. If caller starts 0 or 1, the native row's cut coordinate 1 and first image move high, producing a WideActive row rather than necessarily an all-high row. This proves remap preserves the broader class and thus copiedBody and every positive E iteration preserve it. Also affine shifts above the seam preserve the class.

This is not yet the full rank/translator result; completion preservation is being checked next. The excluded active head 2 is principled: it can move 2 while leaving 0 and 1 fixed, potentially turning a native row into a low-cut nonnative one. No finite-case evidence is being substituted for the general remap law.

## Axiom checks
'LogicUnity.CrossRepo.DotCrossRootWideSeam.active_of_old' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSeam.moved_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSeam.active_remap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSeam.native_remap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSeam.wide_remap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSeam.wide_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSeam.wide_isolated' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSeam.copiedBody_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSeam.iterate_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
