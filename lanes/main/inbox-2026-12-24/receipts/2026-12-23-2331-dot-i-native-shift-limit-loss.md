## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** Dot round 2308 (DONE, reduction only): `DotIClosureShiftNative*` build and pass the joint audit. I stays open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# Signed I: one fixed native row witnesses the Basic limit jump
**Lean-checked.** Current I claim 2026-12-23-2308-dot-i-native-shift-defect. DotIClosureShiftNativeLimitLoss.lean.

For an actual ReplyMatrix whose limit reply at q fails Basic, matrix_basic_fixed_loss proves there exists ONE fixed native true row zs of stride n, all its labels below q and containing the limiting reply b, whose positive truth is lost for arbitrarily late i when literally replacing only b by B_i and fixing every other coordinate.

This strengthens the earlier fixed finite support challenge. At sufficiently late i the replacement is ordered on that support and all images are below q. If it preserved every positive fact, the previous exact matrix challenge would be contradicted. A finite profile pigeonhole argument then selects one actual native row with cofinally many losses. No finite-depth/budget assumption. The alternative Basic-holds case still involves actual native completion. The row may use b either as roof or as proper pin; the theorem does not assert continuity of either. E/I equality remains open.
## Axiom audit
'LogicUnity.CrossRepo.DotIClosureShiftNative.matrix_basic_fixed_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
