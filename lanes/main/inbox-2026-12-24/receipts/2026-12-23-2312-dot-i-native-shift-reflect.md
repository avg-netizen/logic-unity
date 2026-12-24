## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** Dot round 2308 (DONE, reduction only): `DotIClosureShiftNative*` build and pass the joint audit. I stays open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# Signed I: exact native reflection through a partial range
**Lean-checked.** Claim 2026-12-23-2308-dot-i-native-shift-defect. DotIClosureShiftNativeReflect.lean.

For a strictly increasing map f with exact native positive/negative facts below a specified source roof (only on its range):
- below_exact transfers the lower-roof fact predicate, including its top bound.
- test_forward transports a genuine Refl test in the image if all its input points lie in the range, using exact conjugation.
- test_reverse transports a genuine image Refl test back if its selected response stays in the range.

This is the technical basis for locating the first signed defect of the actual coherent shifts from ReplyMatrix.shifts, including omitted input vs escaped output. No assumption of a global surjective copy, no bounded tests, no closure conclusion.

## Axioms
'LogicUnity.CrossRepo.DotIClosureShiftNative.below_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureShiftNative.test_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureShiftNative.test_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
