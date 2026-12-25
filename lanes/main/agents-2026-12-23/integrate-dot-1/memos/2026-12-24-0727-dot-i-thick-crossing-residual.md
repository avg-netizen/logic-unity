# I: strengthen sparse-core crossing to actual thick row (Width 1)
**Lean-checked**, ThinRestore, ThinDescend, ThickCore. The tail descent proof works with OldThin: actual old-headed rows that have a proper coordinate beyond the base need only be thin (one genuine pivot with adjacent roof), even if their HEAD is nonsparse elsewhere. Both source and image thinness follow from the same OldThin assumption; no sparsity assumption is silently used. Thus the Class III noncore terminal gain requires an actual thick older-core row properly crossing its relative component root. Independently the original positive splice loss cannot come from a thin SOURCE row because its roof would have to equal the chosen split c outside the finite support. Every thick true row gives Width 1 at its actual first pivot. Combining the branches, the first noncore positive failure requires a positive core strictly between the last cut and failed predecessor with a genuine Width 1 row. Positive step succeeds when all such cores have Cap 0, even if some are nonsparse (stronger than previous sparse hypothesis). Full I and core predecessor remain open.
[Reading last 15 lines (total: 15 lines)]

/var/tmp/dot-i-positive-dec24/DotIClosurePositiveRepairThinRestore.lean:102:20: warning: Variable name `bound` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.thin_of_sparse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.thin_fixed_restore_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.tail_preserve_high_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
[Reading last 13 lines (total: 13 lines)]

'LogicUnity.CrossRepo.DotIClosurePositiveRepair.tail_restore_refl_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.tail_basic_at_local_cut_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.tail_descends_all_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.relative_root_tail_descends_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
[Reading last 16 lines (total: 16 lines)]

'LogicUnity.CrossRepo.DotIClosurePositiveRepair.thick_width_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.thin_fixed_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.actual_cap_gain_requires_thick_crossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.first_positive_failure_requires_width_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.positive_step_of_cap_zero_old_cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
