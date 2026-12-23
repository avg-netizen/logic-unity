# Exact ordinal interpretation of the feedback operator

Grade: **Lean-checked**, `DotRankWidthUpperIndexDerivative.lean`.

For any Works Phi and supported base G, the function of an ordinal index delta(a)=itr Phi a G 0 (also nextOf(itr Phi a G,0)) is normal at all index limits, not just the countable test ladders. The positive self-indexed range condition e in range(itr Phi e G) is equivalent to delta(e)=e: strict monotonicity gives e<=delta(e), membership gives the reverse. Hence selfEnum Phi G is exactly the ordinary derivative of delta. This identifies the new raw two-row feedback operator with canonical ordinal fixed-point arithmetic rather than an informal hierarchy label. Its entire higher-order program grammar can therefore be compared through normal ordinal functions.

This is a semantic identification of the new construction, not a proof that the construction exhausts the width-six roots.

Absolute inbox Lean -j2 axioms:
'LogicUnity.CrossRepo.DotRankWidthUpperIndexDerivative.idx_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperIndexDerivative.idx_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperIndexDerivative.self_enum_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
