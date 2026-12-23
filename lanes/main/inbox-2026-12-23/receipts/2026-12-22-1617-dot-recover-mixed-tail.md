# RECOVER: mixed compiler words on a uniform power image
Claim: 2026-12-22-1457-dot-recover-full-observations

Grade: Lean-checked general functional-action lemma, with only standard axioms. Actual mover specialization is written but not yet checked against the heavy import.

For a generator f, define a threshold N and displacement d entirely from the compiler word: gen=(0,1); comp(A,B)=(max(N_A,N_B),d_A+d_B); app(A,B)=(d_A+max(N_A,N_B),d_B). All displacements are positive and N+d is at most the leaf count. The theorem is an equality of maps on the n-th image: w(f^n x)=f^(n+d) x for every n>=N. The application case uses precisely the Laver intertwining identity. No ordinal assumptions or total F enter this argument.

On tuples in a common n-th image, every mixed-word graph edge, including its negation, cancels to a d-th power edge on the preimages. The complete order and all of these signed edges transfer if the preimage power age transfers; a finite set of arbitrary mixed words always has a common finite threshold. This genuinely covers application words, not just words that preserve the original critical sequence.

**Restriction:** this does not settle full RECOVER. For an actual mover the generator moves its critical point while self-application fixes it; they agree everywhere in the first image. Thus not every observed pattern can be moved into a deep power image. It remains necessary to handle genuinely nonrange points. Do not assert that cofinality eliminates this obstacle.

Deliverable DotRecoverFullMixedTail.lean. Actual specialization DotRecoverFullMixedActual.lean is still scratch, not a claimed receipt.

```text
'LogicUnity.CrossRepo.DotRecoverFullMixedTail.Expr.depth_shift_le' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullMixedTail.Model.eventual' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullMixedTail.Model.tail_edge' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullMixedTail.Model.tail_transfer' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullMixedTail.Model.first_image_agree' does not depend on any axioms
```
