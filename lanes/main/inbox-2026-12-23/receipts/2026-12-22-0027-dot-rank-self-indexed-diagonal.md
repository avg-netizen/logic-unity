# The dynamic self-indexed diagonal is attained by a literal width-six operator (00:27 Central)

Grade: **Lean-checked**, file `DotRankWidthUpperSelfIndex.lean`. This is a general new higher-order constructor in the linked kernel calculus, not an approximation of one more attained ordinal.

Let Phi be ANY Works tail transformation and (T,G) any supported linked kernel. Put d(z)=nextOf(itr Phi z G,z). On any actual ranked nonempty linked tape U of epsilon rank z, append Phi.op T and ONE six-entry readAt row. The actual ordinary copy under the first appended Phi row copies the **entire current prefix U**, not the original seed alone. Existing move_eps supplies exactly the new rank d(z), and the copied tape is stable, so full M contributes no extra completion. This literal operation therefore dynamically feeds the rank of the current tape back as its hierarchy index. Its segment shifts correctly and can be repeated by actual dyadic E expansion; each traversal recomputes the current index. Add one normal closing link. The rank of that finite stable root is exactly sup_m d^[m](z).

The supremum is the least e>z with e in range(itr Phi e G). Proof: all lower-index finite iterates fix cofinally many ladder points, then fix their supremum by normality; any candidate self-indexed point above z strictly bounds every ladder step. The positive self-indexed points form a closed unbounded set, with a normal epsilon-valued enumerator selfEnum. 

**The central payoff:** selfOp Phi is itself a Works tail transformation, with only two added rows (readAt and closing node). The generic Works proof establishes shift, literal rank, normality and fixed-point semantics, and it uses width <= n whenever Phi does, for every n>=6. Thus this operator may itself be iterated, moved under any base, composed with other supported constructions, or subjected to the same higher self-indexed diagonal. Cofinally many actual ranked linked width-six tapes satisfy their own index equation for ANY fixed such supported hierarchy. No display or universal rank-existence assumption.

This was not the earlier statement that the abstract linked supremum belongs to its self-indexed range, nor the previous ladder lower bound. It proves actual finite literal attainment and uniform reusable closure. It remains a lower/closure law; the rank upper invariant and equality with U are still open. The subsequent attack is on whether this construction can refute even dynamic scalar-index upper schemes and how far a genuinely higher-order grammar can be calibrated.

Absolute inbox Lean -j2 axioms:
'LogicUnity.CrossRepo.DotRankWidthUpperSelfIndex.self_works' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperSelfIndex.self_op_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperSelfIndex.self_cofinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperSelfIndex.self_point_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperSelfIndex.self_least' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperSelfIndex.self_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperSelfIndex.self_tape' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperSelfIndex.self_close_tape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperSelfIndex.self_close_width' depends on axioms: [propext, Quot.sound]
