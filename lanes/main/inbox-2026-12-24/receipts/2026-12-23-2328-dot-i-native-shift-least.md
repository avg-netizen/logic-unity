## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** Dot round 2308 (DONE, reduction only): `DotIClosureShiftNative*` build and pass the joint audit. I stays open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# Signed I: every actual reply shift has a least native defect
**Grade: Lean-checked.** Current I claim 2026-12-23-2308-dot-i-native-shift-defect.

DotIClosureShiftNativeLeast.lean turns the actual previously checked coherent shifts of a ReplyMatrix into native first-defect certificates. The omission of an IntervalShift a→t is exactly [a,t). Given a lost positive row, choose the least SOURCE roof with any changed native sign (may be a gain rather than a loss). Every smaller source roof is exactly signed on the range. At this first roof, loss_path/gain_path gives full negative induction, not a finite exchange budget. Therefore for every sufficiently late pair of matrix replies i<j there is such a native defect at a roof c with B_i≤c<Y_{i+1}, and a genuine trace ending at an omitted-input Basic witness, a forced omitted-output Basic witness, a missing request, or a successful image answer in the omitted interval with no in-range successful answer. LossPath.lands and GainPath.lands display the actual terminal cases.

This is a quantifier-correct global reduction of the native shift failure. It does not exclude the omitted-interval witnesses, hence neither I closure nor its negation is proved. Next try eliminating missing requests/answers for straddling rows, then attack the remaining finite reflection holes via the cut/pin geometry rather than increasing fixed budgets.
## Axiom audit
/tmp/dot-i-linked-dec24/DotIClosureShiftNativeLeast.lean:14:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotIClosureShiftNative.shift_range`:
  [WellFoundedLT Ω]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT Ω] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/tmp/dot-i-linked-dec24/DotIClosureShiftNativeLeast.lean:33:24: warning: Variable name `s` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'LogicUnity.CrossRepo.DotIClosureShiftNative.shift_missing' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureShiftNative.least_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureShiftNative.LossPath.lands' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureShiftNative.GainPath.lands' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureShiftNative.matrix_least_defects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
