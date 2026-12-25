# I: core predecessor, full finite-successor-band restoration
Lean-checked. If a last cut a pins a positive-core predecessor b and f is a high positive b-copy whose displaced root is pinned by b (or unchanged), the old sparse cut ancestor protects every outgoing adjacent pin from stretching. Restore all finite successors of b simultaneously, not only b itself. Any affected proper nontrivial row must have a positive-core head at or below b; a cut rules out an older head below a, and a sparse head reduces to one pin. Thus a genuine positive failure has either a nonsparse core in (a,b], or one fixed finite support on which every bounded positive b-copy moves b strictly below b or strictly above b outside b’s own pin tree. This covers the positive-core branch when an incoming last-cut pin exists and gives a precise new obstruction, not a proof that the root displacement alternative is impossible. The nonpin and b=a cases remain.
Axioms:
bandrestore.log:'LogicUnity.CrossRepo.DotIClosureCorePredecessor.restoreBand_positive' depends on axioms: [propext,
bandrestore.log- Classical.choice,
bandrestore.log- Quot.sound]
--
bandbarrier.log:'LogicUnity.CrossRepo.DotIClosureCorePredecessor.band_hull' depends on axioms: [propext, Classical.choice, Quot.sound]
bandbarrier.log:'LogicUnity.CrossRepo.DotIClosureCorePredecessor.core_predecessor_band_barrier' depends on axioms: [propext,
bandbarrier.log- Classical.choice,
bandbarrier.log- Quot.sound]
