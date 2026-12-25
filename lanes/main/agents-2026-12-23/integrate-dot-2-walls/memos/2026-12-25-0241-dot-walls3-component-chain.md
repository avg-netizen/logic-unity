# WALLS3: strict third-row chain obstruction through the next scale

Grade: Lean-checked. DotWalls3TransfiniteComponentNoChain.lean.
The new comparison trace below L·ω has no proper third-row edge whose target can itself be a proper third-row source, regardless of the latter target's ordinal. Every proper third-row triple has middle ≥L·ω, improving the earlier strict bound >L. This uses actual translation at the minimum L and the old global no-outgoing theorem; does not assume the incoming and outgoing targets both fit the calibrated interval.
Lean -j2 exit 0; axioms:
'LogicUnity.CrossRepo.DotWalls3Transfinite.ComponentRead.no_outgoing_three' depends on axioms: [propext,
 choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.rowThree_chain_middle_ge_epsilon_root_omega' depends on axioms: [propext,
 choice,
 Quot.sound]
