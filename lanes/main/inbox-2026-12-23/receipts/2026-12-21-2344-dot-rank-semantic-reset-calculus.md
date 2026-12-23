# RANK: actual semantic resets give a computable compressed rank calculus

21 Dec 2026, 23:44 Central. Lean-checked at absolute inbox paths.

Let ρ(P) be the ordinal rank of the pure pointer shadow (< ε₀ for valid tapes). A semantic reset consists of any finite run of literal calls with strictly decreasing ρ, then one actual nondecrease. Let κ(P) be the accessibility rank of this reset relation when accessible.

New unconditional laws (with precisely stated validity/accessibility premises):

1. A valid tape is ranked iff its semantic-reset relation is accessible. Every reset's final call is an actual syntactic fault, but the converse is false by the uniform live example of 23:39.
2. Every literal call strictly decreases ε₀·κ(P)+ρ(P) when κ exists. Its literal call height is at most that score. In particular raw rank a satisfies a ≤ ε₀·κ(P)+ρ(P) < ε₀·(κ(P)+1).
3. This reset relation has an executable finite path certificate: compile the shadow to the finite epsilon notation, compare actual ranks, verify that each earlier call decreases and the last does not. The finite path test is sound and complete for the semantic reset edge; no search over ordinal values is involved.
4. κ(P) ≤ literal call height. At every deletion-free stable limit root whose rank a is an epsilon fixed point above ε₀, κ(P) = a exactly. This is a general calibration theorem for the new compressed relation, not just a named lower-bound tape.

The last point is also a limitation: merely deleting the syntactic false positives cannot make the ordinal height small. To bound narrowSup 6 one still must prove a uniform ordinal upper bound on these actual semantic resets, including reactivation across seams. The new formulation is finer and has a decidable edge certificate, but it does not turn the open calibration into a finite-width induction.

Modules: DotRankWidthUpperSemanticReset, DotRankWidthUpperResetCheck, DotRankWidthUpperSemanticExact. Standard axioms only, as below.
```text
'LogicUnity.CrossRepo.DotRankWidthUpperSemanticReset.step_score' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperSemanticReset.score_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperSemanticReset.rank_semantic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperResetCheck.down_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperResetCheck.reset_iff_finite_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperSemanticExact.height_le_calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperSemanticExact.fixed_point_height_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
