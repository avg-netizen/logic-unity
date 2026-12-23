# RANK W: first reset-path criterion and external-register obstruction

Claim: 2026-12-22-1332-dot-rank-width-compression (ongoing).

[Lean] DotRankWidthCompressionCriterion.lean: a non-functional simulation matching each semantic reset by a nonempty actual raw-call path bounds reset height by controller call height. No separate match for strict pure-shadow drops. At an epsilon-ranked source above ε₀, the reset-height lower bound and calls_exact for a stable deletion-free limit controller give actual rank domination. If this covers cofinal linked epsilon sources by width n controllers, linkedSup n = stableSup under LinkedRanked. The linked-rank-existence and controller hypotheses are explicit; this is a sufficient test, NOT a solution of W.

[Lean] DotRankWidthCompressionExternal.lean: before the affine cut, every moved tracked name must be explicitly present in the copier's initial segment, which has at most two entries at literal width six. Given at least three distinct tracked names all strictly below the affine cut at every stage, every width-six stage must fix the least tracked name. Induction proves this for arbitrary finite sequences of stages, not just single moves. The ordered valid width-eight row [3,4,5,6,7,8,9,10]/3 moves the external list [3,4,5] to [6,7,8], so it cannot be factored into such a width-six external-only path. Any successful local compression must promote some names into an affine region, drop and recover some names, or use wider live rows created by completion. This does NOT exclude path simulations that do those things, or W itself. Next attack: literal realization of the obstruction in a stable M call, then generalize to every fixed width and test the escape via affine promotion.

Absolute inbox checks, standard axioms only:
/srv/vault/_Inbox/gemini/logic-unity/DotRankWidthCompressionCriterion.lean:54:28: warning: Variable name `h` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'LogicUnity.CrossRepo.DotRankWidthCompressionCriterion.sim_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionCriterion.rank_le_controller' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionCriterion.compression_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionCriterion.compression_W' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionExternal.external_named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionExternal.ExternalStage.least_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionExternal.arbitrary_stages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionExternal.no_external_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
