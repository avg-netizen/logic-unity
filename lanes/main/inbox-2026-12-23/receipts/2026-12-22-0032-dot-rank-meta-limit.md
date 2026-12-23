# A reusable limit across changing higher-order transformations

Grade: **Lean-checked**, `DotRankWidthUpperMetaLimit.lean`.

For any Works tail transformation Phi, the two feedback rows of selfOp may be copied repeatedly while leaving the original two anchors j,q fixed. Each actual repetition gives selfOp^[n] Phi (not just itr Phi n). Its supported normal function on G is metaFn(Phi,G,n), and its range fixes all functions from earlier repetitions. One actual closing node over precisely those two rows yields the supremum of the next-values of this entire sequence, by the actual dyadic E expansion.

The corresponding three-row addition metaOp Phi is itself a Works tail transformation of unchanged width n>=6, with function derivFamily(metaFn Phi G). Thus the full common fixed-point enumeration for ALL finite higher feedback transforms has an exact literal width-six implementation and may itself be used in future higher transforms. The proof applies to arbitrary sound Phi and every supported base, not one selected ladder or one new ordinal number. It goes beyond the fixed finite dynamic-index library obstruction of the prior memo. 

No claim of a matching upper bound or of full arbitrary-width cofinality. Next attack: isolate the general appendable meta-transform interface so closure is available for arbitrary finite heterogeneous higher-order programs instead of repeating only selfOp.

Absolute inbox Lean -j2 axioms:
'LogicUnity.CrossRepo.DotRankWidthUpperMetaLimit.meta_tape' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperMetaLimit.meta_limit_works' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperMetaLimit.meta_width' depends on axioms: [propext, Classical.choice, Quot.sound]
