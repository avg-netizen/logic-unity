# Global obstruction to scalar composition of the local operators (00:13 CST)

Grade: **Lean-checked**, no display and no hypothesis that every width-six tape ranks. Deliverable: `DotRankWidthUpperScalarClosure.lean`.

The preceding copy and completion bounds give actual Flow operators, but it is not enough to turn them back into scalar ordinal functions and feed their outputs into the next earlier-context assignment.

Define Generated(u) as the inductive closure of all scalar seed values <=u under evaluation of *any* finite script in any environment whose actually used values are themselves generated. No common script, length, arity, channel choice, or number of substitutions is assumed. Every such value stays strictly below each epsilon fixed point e>u; proof uses the principal arithmetic at e, with the script exponent below epsilon-zero. The two exact local raw operators preserve this class: actual copied intervals with arbitrary proper-predecessor selectors, and actual full completion shadow words. Thus any finite acyclic scalar compiler assembled from these actual operator laws and a bounded seed set is covered.

Let L6 be the supremum of the actually ranked linked width-six tapes. For every u<L6, RankLinked.below_eps supplies a ranked stable width-six tape of an epsilon rank e strictly greater than u. **Every Generated(u) value is strictly less than that genuine rank e.** Consequently the whole compositional scalar scheme cannot majorize even this ranked width-six fragment. This is stronger than one reset counterexample and covers recursively reusing previous output values, not just taking the maximum over pure shadows.

The restriction is important: the obstruction concerns bounded seed scalar evaluation of these finite scripts. It does not rule out a genuinely higher-order operator semantics with an additional diagonal/fixed-point constructor, a dynamic unbounded source of earlier context values, or an upper invariant outside this grammar. The width-six calibration itself is still open.

Absolute inbox Lean -j2 axioms:
'LogicUnity.CrossRepo.DotRankWidthUpperScalarClosure.copied_generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperScalarClosure.completion_generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperScalarClosure.script_below_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperScalarClosure.generated_below_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperScalarClosure.scalar_composition_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
