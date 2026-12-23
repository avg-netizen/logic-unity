# RANK: dry semantic resets and failure of the maximum named shadow

21 Dec 2026, 23:58 Central. Lean-checked.

**Dry semantic reset with no new names.** The new families begin with any finite number of independent roots and a small even-row rail. A stable valid width-six input performs an actual M call equal to its literal copy, with all completion passes inert. In the stronger family its two pure shadow suffixes at b=n+3 are [0,b,b+1,b] and [0,b,b+1,b+1]. Their sizes strictly increase (respectively omega^(omega+1) and omega^(omega^2), with the same finite initial summand). Every child's shadow pointer is already named in the old shadow. Thus a true semantic reset need not open a completion seam or introduce a pointer name. Width growth and rank resets are distinct; an invariant controlling width growth alone cannot bound rank.

**Parent antitonicity fails even in the pure calculus.** For every n, moving only the last positive pointer in 0 followed by n+2 copies of 3, to the preceding slot n+4, raises exact pure rank. The earlier word has rank omega^(n+2); a literal opening of the later word already reaches rank omega^(n+4). This rejects a proposed monotonicity-based copy upper bound, not a new isolated attained-rank report.

**A stronger candidate also fails.** Instead of the existing shadowAddress choice, let every row choose root 0 or *any* named earlier positive pointer, and take the maximum rank over all these pure words. An explicit valid stable width-six dry copy has a selected pure child word [0,3,3,5,6,6] whose rank exceeds every selected pure source rank. The finite certificate checks all source choices exactly by the Lean pure-pointer comparator. This check had one specific goal and stopping condition: falsify the universal maximum-selector invariant. There is no open-ended enumeration. The result does not compare full raw ranks.

Modules DotRankWidthUpperParentObstruction, DotRankWidthUpperDryReset, DotRankWidthUpperDryOldNames, DotRankWidthUpperMaxShadow. These rule out charging only fresh names, completion seams, coordinatewise earlier/later parents, or even the maximum of the available named pure rank choices. We now need a bound on compositions at the operator level, not another scalar correction.

Absolute inbox checks. Printed axioms:
```text
'LogicUnity.CrossRepo.DotRankWidthUpperParentObstruction.rank_counterfamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperDryReset.dry_semantic_reset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperDryOldNames.dry_semantic_reset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperMaxShadow.all_named_shadows_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperMaxShadow.max_shadow_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
