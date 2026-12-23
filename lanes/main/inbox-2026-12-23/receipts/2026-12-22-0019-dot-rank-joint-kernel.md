# Heterogeneous joint range-limit and common fixed-point law (00:19 Central)

Grade: **Lean-checked**. Deliverable: `DotRankWidthUpperJointKernel.lean`. General law, not a new individual ordinal or finite case. No display or universal rank-existence premise.

Given any finite nonempty list of already supported linked normal kernels (T_j,F_j), concatenate their literal step blocks with the exact slot shifts, then close the entire concatenation by one real limit row. Starting on a ranked epsilon tape of rank z, each traversal raises the rank successively to the first F_j-value above the previous rank. The least simultaneous nonzero *limit point* of all the ranges above z is exactly the supremum of the iterated traversals; the dyadic E-family of the closing row attains that ordinal. This is not claimed to be the first common range value, which would be false when a finite traversal already reaches a common value.

The simultaneous limit points form a closed unbounded set. Its ordinal enumerator is normal, epsilon-valued, and the actual concatenation+closing row supports it as a Kernel. If all input kernels have width at most n (n>=6), the resulting supported kernel also has width at most n.

In particular, applying the existing large diagonal to each member of an arbitrary finite library and then this construction gives **cofinally many actual ranked linked width-n tapes whose epsilon rank is a common fixed point of every member of that library.** This applies at n=6, unconditionally to the actually ranked linked fragment. Thus the width-six rank supremum cannot be exhausted by bounded seeds plus any fixed finite library of supported scalar normal functions merely closed under finite application, even if it also uses the previous arbitrary finite Flow script composition. For a genuine upper invariant, the changing normal-function family/diagonal itself must be represented, rather than freezing the library.

This does not establish whether any fixed width is cofinal in U or provide an upper bound for narrowSup 6. It strengthens the exact lower/closure law and identifies an obstruction to fixed-library scalarization, rather than adding one more diagonal rung.

Absolute inbox Lean -j2, printed axioms:
'LogicUnity.CrossRepo.DotRankWidthUpperJointKernel.joint_fixed_cofinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperJointKernel.range_at_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperJointKernel.joint_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperJointKernel.closed_width' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperJointKernel.joint_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperJointKernel.joint_tape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperJointKernel.joint_width' depends on axioms: [propext, Quot.sound]
