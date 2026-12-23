# RANK W: exact elimination of an excess caller

Lean-checked. In a paired-column excess even caller, the first two target columns coincide with its donor cuts. With at least four pairs, deleting those first two source columns and retaining their two target columns as separators yields a valid balanced-even caller, with the same cuts. The entire physical ordinary-copy output, and hence the M rank for a high-headed transient caller, is unchanged if those two source registers are not read by the actual donor.

Conversely, no balanced-even caller with the same cuts can preserve the same copied tape if either cut-hitting source register is live: a moved external register of any balanced-even caller lands strictly above its upper cut. This is an iff (not just a sufficient normalization rule), including arbitrary width and arbitrary stable or unstable donor ancestry. The forward rank statement does not assume that the original rank exists.

The existing Wide.Excess.trace_under in the repository already proves no new excess shape is created by a raw cone; we do not duplicate it. The new result locates exactly which live data prevents the elimination of excess from a transient caller with a fixed donor and fixed physical output. It does not rule out a rank-only simulation or eliminate excess in earlier rows.

Module LogicUnity.CrossRepo.DotRankWidthCompressionBalance, absolute inbox check:
'LogicUnity.CrossRepo.DotRankWidthCompressionBalance.balanced_no_cut_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionBalance.balance_exact_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionBalance.copy_congr_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionBalance.balance_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionBalance.balanced_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionBalance.balanced_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionBalance.balanced_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
