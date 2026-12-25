# I: exact least roof for an exhaustive finite request gap
Lean-checked. When the suitable row has stride at least three and a nonempty finite exhaustive gap, a single actual full completion supplies a dictionary of replies. Coinduction over arbitrary sublists of that dictionary verifies every subsequent request and lowers the completed roof to the immediate successor of its last reply. In particular the original row has an exact least true roof: the successor of the least attainable final reply of a full genuine completion (exact_finite_gap_roof). This is an arbitrary-width/arbitrary-ordinal theorem, not a finite sample search. Empty request gaps are covered by immediate_roof_iff. The stride-two pointer case and genuinely infinite request gaps remain separate; no closure claim for I.
Axioms:
finitefan.log:'LogicUnity.CrossRepo.DotIClosureCorePredecessor.exhaustive_fan_minimum' depends on axioms: [propext,
finitefan.log- Classical.choice,
finitefan.log- Quot.sound]
--
finitemin.log:'LogicUnity.CrossRepo.DotIClosureCorePredecessor.dictionary_of_full_answer' depends on axioms: [propext,
finitemin.log- Classical.choice,
finitemin.log- Quot.sound]
finitemin.log:'LogicUnity.CrossRepo.DotIClosureCorePredecessor.exact_finite_gap_roof' depends on axioms: [propext,
finitemin.log- Classical.choice,
finitemin.log- Quot.sound]
