# CROSS-ROOT: universal completion factorization and actual low-cut obstruction

Status: Lean-checked, inbox-only, claim 2155 remains active for the dynamic seam extension.

1. DotCrossRootLowCutComplete.lean: every suitable row completion in a valid affine-inflated suffix factors as the same physical completion in the base-compressed body, with no WideBody/Isolated assumption. This uses the actual copied_insertions theorem; the old high-tail guard was needed only for the row-class invariant, not for completion itself.
2. DotCrossRootLowCutContext.lean: arbitrary Normalizes paths in the suffix lift with arbitrary valid prefix. Canonical completion of inflate U D is inflate (canonical U) X, where canonical(base++D)=base++X. Neither input needs to be stable. This is an exact universal factorization, not a rank comparison.
3. DotCrossRootLowCutCounterexample.lean: the proposed high-image erasure is FALSE. The valid P=base++[root3,root4,([0,1,3,5,6],2)] has low cut 1, rank 8, while its stable dropped prefix has rank 2. Actual Copied appends [([3,5,6],1),([3,5,6,7],1)], every entry >=3. The later high-headed M reads the old roots and reproduces paid native rows. The proof is a literal finite M/successor path and rank constructors, not a numerical conjecture. R1Calculator endpoints 2,8 and exclusion of 3,9 checked by decide. This disproves unconditional rank-neutrality of a high-headed copied image; it is not a claim that all low cuts are bad.
4. DotCrossRootLowCutInternal.lean: actual one-step affine transport of arbitrary valid suffixes when the current successful M, if any, has lower cut >=3. Failed low-cut copies, all native successors and native E transport without any row grammar. For M the prefix becomes canonical, independently of whether a row begins at 2. The remaining obstruction is a reachable successful low-cut M, not merely a syntactically unsafe row.
5. DotCrossRootLowCutRank.lean: let InternalTree P mean every reachable M in the actual raw call tree of P has lower cut >=3. Under this precise semantic hypothesis, affine inflation has exact rank = selected prefix rank + body rank, where prefixFor chooses raw U iff Clear and canonical U otherwise. Erasure and canonical-prefix rank necessity prove the iff of rank existence. This is stronger than the closed WideBody and Clear classes; no assumption of general_i1 is used. The hypothesis is not yet an effective universal test. The next step is a sound executable certificate and omega/repetition law with independently certified completed body.

All five modules standalone checked at absolute inbox paths via wrapper -j2, exit 0. Axiom output:
'LogicUnity.CrossRepo.DotCrossRootWideSeam.completion_any' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSeam.normalize_any_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSeam.canonical_inflate_any' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutCounterexample.copy_actual' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutCounterexample.image_all_high' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotCrossRootLowCutCounterexample.copy_gain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutCounterexample.step_rank_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutCounterexample.prefix_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutCounterexample.finite2_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutCounterexample.finite8_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCut.M_context_internal' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCut.internal_step_any' depends on axioms: [propext, Classical.choice, Quot.sound]
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootLowCutRank.lean:15:34: warning: Variable name `ne` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'LogicUnity.CrossRepo.DotCrossRootLowCut.sum_ranked_internal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCut.rank_context_internal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCut.erase_internal' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCut.canonical_prefix_ranked_internal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
