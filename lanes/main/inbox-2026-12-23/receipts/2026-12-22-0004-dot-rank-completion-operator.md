# Rank upper invariant — exact operator of a completion (00:04 Central)

Grade: **Lean-checked**, actual raw completion families of arbitrary finite width. Follows the copy-operator result at 23:59, not a new isolated width case.

Deliverable: `DotRankWidthUpperCompletionOperator.lean`.

For a suitable row at slot i, and any increasing finite completion parameter list T inside its gap, the cut word of its actual completion family is gapLo :: T. Its shadow word has the form p :: T.map gate, where p < i (the initial short forest node is treated separately), and every gate value is earlier than i. Therefore the full shadow Flow operator is an ordered concatenation of already supplied external values, with no internal slot or loop references. This is independent of the length of T. It separates wet completion from the genuine substitution operator of copying. It does not establish closure of a global ordinal context estimate, or rank upper bounds for arbitrary width-six roots.

Absolute inbox build, Lean -j2, standard axioms only:
'LogicUnity.CrossRepo.DotRankWidthUpperCompletionOperator.completed_cut_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperCompletionOperator.completed_shadow_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperCompletionOperator.completed_shadow_operator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
