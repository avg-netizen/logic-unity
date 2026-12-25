# I: GLOBAL relative tail-cut descent, with sparse older crossing heads
**Lean-checked**, four independent inbox modules TailCutBase, TailRestore, TailRefl, TailDescend. This is a new global repair argument, not a finite-case sweep. A LOCAL tail cut at roof z tests only actual full rows headed at/above the tail base and all source labels strictly below z. Recursive finite crossing witnesses track its greatest local base below every test point; those base points also reach the associated test points natively. All crossing witness roofs fit into the source reflection. In pulling back a cut, load the original row's last proper point (it maps strictly earlier), so every retreat boundary stays above all original proper pins. Restore the high side: old fixed sparse heads are preserved even if the pivot/roof crosses the splice, because adjacency forces the boundary's image to agree with it. Old noncore heads confined below the fixed prefix also preserve. Tail-headed rows spanning the split only at the roof are preserved by induction at the smaller image roof. Full completion follows by coinduction. The greatest local cut below an arbitrary target reaches that target, and lifting up along that Reach needs no global Safety.
Main result tail_descends_all: under OldSafe at successor base b (every old-headed true nontrivial row either confined below b or sparse head), LOCAL tail cut terminal descent holds for all widths and all source/target roofs, with the cut tested up through the source roof. In particular actual relative-root cuts in a core-free tail satisfy the same descent law even if older sparse cores cross them. OldSafe holds at the successor of any relative root whose older positive cores are sparse. This is a genuine partial closure of the noncore terminal-gain mechanism; the nonsparse older-core proper crossings remain the exact obstacle. Next apply to actual cap residual, eliminating the noncore gain branch unless that same source component has a nonsparse older core cross. 
[Reading last 15 lines (total: 23 lines)]


Note: This linter can be disabled with `set_option linter.unusedVariables false`
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.tail_track_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.tail_base_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.tail_track_finset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.TailTracks.pull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
[Reading last 15 lines (total: 15 lines)]

/var/tmp/dot-i-positive-dec24/DotIClosurePositiveRepairTailRestore.lean:105:20: warning: Variable name `bound` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.oldSafe_of_relative_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.sparse_fixed_restore_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.tail_preserve_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
[Reading last 4 lines (total: 4 lines)]

'LogicUnity.CrossRepo.DotIClosurePositiveRepair.tail_restore_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
[Reading last 13 lines (total: 13 lines)]

'LogicUnity.CrossRepo.DotIClosurePositiveRepair.fact_lift_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.tail_basic_at_local_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.tail_descends_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosurePositiveRepair.relative_root_tail_descends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
