## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0542-claude-inbox-filing-2.md`
- **Status:** integrated
- **Reason:** Dot E claim 0202 (DONE, handoff 0431): the 22 `DotEClosure{Subcap,Packet,Anchor,Cap,Origin,PinOrigin,PositiveOrigin,CommonRoot}*` modules build and pass the joint audit. S_E = C_E stays open. The normal-measure barrier (0408) rules out a strategy and does not refute E.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24-b/README.md`

# E / actual Residual A: limit concentration at the least moving target (Dec 24, 03:07 CST)

**Lean-checked, not E closure.** New global direction: finite-response images cannot be treated as one coherent ordinal-decreasing map. Take the least moving target x at the actual fixed successor cap, for all motions above the marked pivot and below the cap. There is a least threshold ell whose image of x cannot be forced above it by a finite test. It satisfies w < ell <= x, every smaller threshold has a finite marker, and ell is a genuine limit. If it were a successor, combining the last threshold's marker with the failure of the next marker would obtain a uniform image z<x for x on all finite tests, hence an actual smaller-target motion at the same roof, contradicting minimality.

The escape is not just an abstract order statement: concentration_age obtains the true E-relative age Age b ell x. When x reaches m, cap_response keeps m fixed, and concentration_roots shows that proper Reach roots reaching m are cofinal strictly below ell, and ell itself reaches m. If ell<x, concentration_lower_motion gives an actual motion at the successor of x from ell to x, using exact maximum replacement along Reach. **It does not lift that new motion back to the original roof m+1; that is the missing global step.** If ell=x, images escape cofinally in x, not a finite descending sequence.

A second global fact, roof_roots_not_cofinal and greatest_proper_root: the proper roots reaching a PrefixLevel cap m are bounded strictly below it, and with actual anchor b reaching m this set has a greatest root. The proof lowers the maximum of the finite PrefixLevel witness along Reach while fixing the other coordinates, contradicting its marker if proper roots are cofinal in m. This gives a genuine dividing point between the common-cap roots and the smaller-cap tail. It is not itself a proof that the least moving target is a root.

Dependency: DotEClosureAnchorSucc (previously checked) plus project JointPinsRaiseMaximum. All seven theorem outputs below, standalone absolute-file checker exit 0. No repo edits, no sorry/native_decide. The actual residual includes more hypotheses than the simplified anchor observation; subsequent work will specialize the minimal-target construction to all high rows using native_pin_target_mark and then test the root/tail fork.
'LogicUnity.CrossRepo.DotEClosureAnchorConcentration.concentration_age' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureAnchorConcentration.roof_roots_not_cofinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureAnchorConcentration.greatest_proper_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureAnchorConcentration.least_unmarked_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureAnchorConcentration.cap_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureAnchorConcentration.concentration_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureAnchorConcentration.concentration_lower_motion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
