# A literal higher-order algebra: arbitrary composition and omega iteration of repeatable meta-programs

Grade: **Lean-checked**, `DotRankWidthUpperMetaAlgebra.lean`.

The preceding selfOp and its omega limit are now instances of a general Sound Meta interface. A Meta adds one fixed-size block to ANY sound tail operator, with base-shift and strong repeat-shift laws (the lower copy cut may lie anywhere between the preserved anchor q and the new block start), supports a sound tail transformation, and has range fixing the input function. Both prior self-indexed feedback and the ordinary diagonal satisfy this interface.

Composition of arbitrary sound Metas preserves it. A generic limit constructor appends just one extra closing row to a Meta's added block: its actual E-children iterate the ENTIRE Meta transformation any finite number of times, and the rank is exactly the first simultaneous fixed point of the resulting function family. The resulting Meta itself satisfies the same shift, width, support, and fixing laws, so the construction can be nested again.

The inductive Program language (feedback, diagonal, sequence, omega) now has a uniform compiler: every finite program, of arbitrary nesting depth and heterogeneous operations, produces an actual Works tail transformation of the same width n>=6. This is a general reusable closure algebra, not an individual hierarchy rung. The rank existence assumptions are only the explicit initial ranked linked tape and the already supported base/tail; no display premise.

It is not yet a completeness theorem for all width-six tapes. The upper-bound problem would require an exhaustive interpretation of the arbitrary high-row/raw completion behavior, or an alternative obstruction. This gives a mathematically sharp candidate language for that comparison.

Absolute inbox Lean -j2 axioms:
'LogicUnity.CrossRepo.DotRankWidthUpperMetaAlgebra.limit_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperMetaAlgebra.Program.literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
