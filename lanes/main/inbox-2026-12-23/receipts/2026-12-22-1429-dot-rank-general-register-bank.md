# RANK W: general actual register-bank replay

[Lean] DotRankWidthCompressionBank: choose n+1 chain aliases and ANY finite stable, valid donor bank D over their prefix, supported below the last alias only on 0,1 and the aliases. There is no bound on donor length or on the number of alias references. If D is initially width ≤6 then so is the generator input; the actual generator move itself works regardless of width of D.

The exact ordinary M child has the generated wide terminal row. Its next copied call succeeds and literally appends image of the last rail, the ENTIRE bank with all rows and steps, and image of the bridge. The register action on donor entries is exactly 0↦b+1, 1↦b+2, x≥4↦b−1+x (on the supported domain). All alias names have the stated consecutive fresh receiver positions. This is not a Python check or an ordinal abstraction; actual M and Copied equalities.

This supplies a real changing-context multi-register primitive beyond the old frozen-coordinate impossibility. It is not yet a compiler for arbitrary wide source tapes or a rank-dominating reset simulation. An arbitrary source may have lower ancestry and live-register relationships that are not identified by a fresh chain of aliases; an exact action in a fresh chart does not itself preserve its rank. Next: linked arbitrary-base placement and two-chart replay, then a real rank comparison of changing representations.

Absolute inbox Lean check:
'LogicUnity.CrossRepo.DotRankWidthCompressionBank.input_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionBank.input_width' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRankWidthCompressionBank.move' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionBank.req_sorted' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionBank.child_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionBank.span_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionBank.bank_admits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionBank.wide_copyable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionBank.register_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionBank.register_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionBank.register_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionBank.bank_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionBank.actual_bank_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
