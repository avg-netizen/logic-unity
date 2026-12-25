# WALLS3: first proper third-row chain obstruction

Grade: Lean-checked. New module DotWalls3TransfiniteNoChain.lean, after GlobalCompare.
For every pure row-three presentation with first proper target T, every proper third-row edge ending below T·E (E is the least epsilon above the exact order-two answer) has no proper third-row continuation anywhere, even beyond T·E. Thus every proper triple chain has middle coordinate at least T·E. The proof follows the finite comparison trace: the only residual positive third-row edge is the unique first edge, whose target is a hard wall. Translation across hard walls and row-one minima transfers any purported outgoing third-row edge back to this base, not merely to an outgoing edge inside the calibrated region.

This improves the previous restart-limit lower bound on triple chains. It does not establish the first 3-chain coordinate exactly, or positivity of the first wall after the epsilon limit. No sub-epsilon numeric claims added.

Lean -j2 exit 0; axioms:
'LogicUnity.CrossRepo.DotWalls3Transfinite.GlobalRead.no_outgoing_three' depends on axioms: [propext,
 choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.rowThree_chain_middle_ge_boost' depends on axioms: [propext,
 choice,
 Quot.sound]
