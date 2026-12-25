# WALLS3: new epsilon component roof absorbs its own root

Grade: Lean-checked. DotWalls3TransfiniteFirstRoof.lean (after Beyond).
Let L=T·E and H=lhB(E), the actual first hard wall after the strictly increasing calibrated prefix. Cofinal earlier sites have arbitrarily long relative reaches (all lengths below L), so the repository's finite-reflection theorem gives L ≤₁ L+ρ for all ρ<L, and continuity gives L ≤₁ L+L. The actual relation L ≤₁ H translates at the row-one minimum L to L+L ≤₁ L+H. Transitivity and the hard-wall property of H force L+H=H. This holds independently of wall positivity.

Consequently a literal continuation of the previous bounded remainder tower is impossible at exponent E. The first roof absorbs L and cannot be obtained simply by adding a remainder bounded by L at the new root. Need a genuinely larger component mechanism. H is not yet proved positive.

Lean -j2 exit 0; axioms:
'LogicUnity.CrossRepo.DotWalls3Transfinite.boost_frontier_reach_double' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.DotWalls3Transfinite.boost_first_roof_absorbs_root' depends on axioms: [propext,
 choice,
 Quot.sound]
