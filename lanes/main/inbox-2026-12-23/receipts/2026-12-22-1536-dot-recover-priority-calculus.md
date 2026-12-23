# RECOVER: exact arbitrary-arity support priority calculus

Status: the abstract results below are Lean-checked. Actual specialization to rank-mover insertion charts is drafted, not yet checked, and full RECOVER is open.

1. SignOrder: a strict total order of independent rational coordinate windows invariant under coordinatewise comparison signs and positive under coordinatewise increases must be lexicographic in an intrinsic priority permutation. Compare spike vectors to get the priority order. A highest-priority gain over all losses wins; proof uses a midpoint and strong induction on the count of losses. No arity bound.
2. Interpolation: ANY pair of strictly increasing finite rational tuples admits a finite straight-line rational interpolation chain such that each adjacent pair is separated into independent coordinate windows and has the same coordinate signs as the original pair. Choose the number of intervals from finite bounds in terms of gaps and displacements.
3. GlobalOrder: local sign invariance on separated windows suffices for the exact same lexicographic priority comparison on arbitrarily interleaving increasing tuples. Transitivity through the interpolation chain gives the global rule. PriorityGlobal establishes the theorem without assuming a particular lex direction.
4. Stencil: any two pairs of separated supports with the same coordinate signs can be drawn from a common finite ordered stencil carrying the two exact membership masks. This is uniform in the underlying linear orders; the construction lists each coordinate's one or two tagged points in increasing order.
5. Digits: finite lists of arbitrary ordinal digits below a positive ordinal base have an injective radix encoding with exact lexicographic comparison on equal-length lists; not limited to finite digit ordinals. This is the proposed realization mechanism for chosen priority orders in actual rank movers using existing image_plus and times_image.
6. FreshCountable: even a COUNTABLE family of images from a smaller infinite ordinal interval cannot cover a cofinal tail of a larger initial prelimit ordinal. This upgrades Fresh's finite avoidance. Intended use: all compiler words simultaneously, not just listed finite W. Actual chart argument drafted but not checked.

The rank-level goal is to apply these to essential-support labels, derive exact priority for all increasing reindexings of a single arbitrary ordinal, then realize the permitted priority types in other movers. This is stronger than only componentwise comparable charts and avoids finite-pattern enumeration. It still would not settle arbitrary mixed application words and unrelated multiple source points.

Checked modules / actual #print axioms outputs:

## priority-inbox
'LogicUnity.CrossRepo.DotRecoverFullPriority.SignOrder.beats_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullPriority.SignOrder.beats_trans' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullPriority.SignOrder.priority_wins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullPriority.SignOrder.priority_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## interpolation-inbox
'LogicUnity.CrossRepo.DotRecoverFullInterpolation.gap_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullInterpolation.mix_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullInterpolation.interpolation_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## priority-global-inbox
'LogicUnity.CrossRepo.DotRecoverFullPriorityGlobal.GlobalOrder.priority' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullPriorityGlobal.GlobalOrder.global_priority_wins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullPriorityGlobal.GlobalOrder.global_priority_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## stencil-inbox
'LogicUnity.CrossRepo.DotRecoverFullStencil.common_stencil' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullStencil.rows_order' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullStencil.rows_signs' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullStencil.rows_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullStencil.rows_right' depends on axioms: [propext, Classical.choice, Quot.sound]

## digits-inbox
'LogicUnity.CrossRepo.DotRecoverFullDigits.encode_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullDigits.encode_lex' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullDigits.encode_inj' depends on axioms: [propext, Classical.choice, Quot.sound]

## fresh-countable-inbox
'LogicUnity.CrossRepo.DotRecoverFullFreshCountable.fresh_countable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
