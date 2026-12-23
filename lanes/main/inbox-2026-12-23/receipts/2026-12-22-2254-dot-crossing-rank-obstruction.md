# CROSS-ROOT / RANK: actual high-cut completion destroys supported insertion

Grade: Lean checked. DotCrossRootCrossingCopyObstruction.lean standalone absolute inbox path exit 0. No sorry/native_decide. This is a decisive structural obstruction to extending crossing_anchored_copy through full M by closing support under predecessor names. It is NOT a refutation of rank monotonicity under the original, stricter Anchored insertion relation itself.

Take H=base++[root3,root4,nodeRow 4 5], A=[([0,2,4,6,7],2)], P=H++[([4,5,6,7],1)], and Q=insertAt H A [([4,5,6,7],1)]. Both P,Q are valid stable, and A is Anchored H. Literal M P gives Pnext=H++[nodeRow 5 6]. Copied Q gives X++S0 where X=H++A++[nodeRow 5 7], S0=[([0,2,5,8,9],2)] with Anchored X S0, just as the general theorem predicts. But actual M Q gives X++S1, S1=[([0,2,4,5,8,9],3),([0,2,4,5,8,9,10],3)]. The exact full completion introduced external pin 4, which is not in the anchor row of X. It is the predecessor of anchor pin 5. Thus even one real M violates the strict Anchored relation.

The tempting repair NearAnchored permits external pins directly in the anchor or one predecessor below an anchor pin. S1 passes this repaired criterion. Now append to the small tape a root at 7 and caller ([3,5,6,7,8,9],2), and append their twice-inserted counterparts to the large tape. The small tape L is actual M and the large R is actual deletion: the newly supplied pin 4, absent from its caller, blocks the copy. The insertion chain is literal: first supported A, then near-supported S1. Both final tapes are stable and ranked.
- Exact rank L = ω^ω + ω, via actual M followed by a Clear forest.
- Exact rank R = ω^ω + 1, via actual deletion followed by a Clear forest.
- Strict rank decrease proved, not just inferred from the case split. R1Calculator endpoints and first outside points checked by decide.
Thus the repaired closure would be false as a rank simulation principle: unrestricted ancestor support is not enough; additional actual-call compatibility is needed. This does not prove no rank-monotone relation exists, nor that arbitrary base affine inflation decreases rank.

Axiom outputs:
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingCopyObstruction.lean:33:10: warning: This simp argument is unused:
  A

Hint: Omit it from the simp argument list.
  simp [H,A̵,̵ ̲anchor, ̲base, ̲nodeRow] at hx lo ⊢

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'LogicUnity.CrossRepo.DotCrossRootCrossingCopyObstruction.anchoredA' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopyObstruction.S0_anchored' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopyObstruction.shadow_anchor_fails' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopyObstruction.S1_near' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopyObstruction.actual_insertion_chain' does not depend on any axioms
'LogicUnity.CrossRepo.DotCrossRootCrossingCopyObstruction.L_actual_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopyObstruction.R_actual_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopyObstruction.strict_rank_decrease' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopyObstruction.left_repr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopyObstruction.right_repr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopyObstruction.left_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopyObstruction.left_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopyObstruction.right_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopyObstruction.right_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
