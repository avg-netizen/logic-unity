# Canonical comparison of the whole heterogeneous grammar, and a literal higher-level closure

Grade: **Lean-checked** modules `DotRankWidthUpperOrdinalOrder.lean`, `DotRankWidthUpperMetaTower.lean`. 

1. The transfinite section recursion Sec(p,f,a) is pointwise monotone in every positive normal base f, by lexicographic induction on the position and coefficient and inclusion of common fixed-point sets. Consequently largeOn is monotone. The semantic iteration hierarchy, self-indexed derivative and ordinary diagonal are monotone even at abstract ordinal indices which do not have literal codes. Feedback dominates the ordinary diagonal. Meta composition and arbitrary nesting of omega limits preserve this semantic order.
2. **Canonical domination:** every finite Program in the heterogeneous meta grammar from 00:34 (arbitrary sequencing and arbitrarily nested omega iterations of diagonal and feedback) is pointwise dominated on every semantically admissible normal tail/base by one member of the single tower canonical n = limit^[n] feedback. This is a theorem over all programs, not a succession of operator examples.
3. **Actual higher-level closure:** for ANY Sound repeatable Meta M, nested limit^[n] M adds ordinary links with a common old pivot. A literal copy of the first such link repeated by the next closing row attains the simultaneous fixed-point enumeration of ALL nesting depths. superLimit M is itself a Sound width-preserving Meta (two additional six-entry links); cofinally many actual linked width-six tape ranks are common fixed points of all towerFn M Phi G n.

The combined consequence is that the whole finite-program grammar (not merely a fixed finite set of programs) is too small to calibrate the full linked width-six supremum, because one can find actual width-six ranks fixing every compiled program. This consequence is being formalized in the next file. No matching upper calibration or full-I-1 solution asserted.

Absolute inbox Lean -j2 axioms, OrdinalOrder:
'LogicUnity.CrossRepo.DotRankWidthUpperOrdinalOrder.program_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperOrdinalOrder.self_sem_compare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperOrdinalOrder.diag_below_feedback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperOrdinalOrder.section_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperOrdinalOrder.large_sem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperOrdinalOrder.itr_sem_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

MetaTower:
'LogicUnity.CrossRepo.DotRankWidthUpperMetaTower.super_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperMetaTower.super_cofinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperMetaTower.super_tape' depends on axioms: [propext, Classical.choice, Quot.sound]
