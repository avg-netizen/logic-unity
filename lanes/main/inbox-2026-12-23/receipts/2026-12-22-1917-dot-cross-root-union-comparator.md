# CROSS-ROOT — full M-free exact comparison and closure of translator domains

**Lean-checked.** `DotCrossRootJunkOrdinalCode` extends the pre-existing pure Script evaluator by zero-weighting the exterior deletion marker, while retaining the UNWEIGHTED exponent calculation (which counts internal cut jumps). The general exterior-environment theorem in PointerCoverEvaluate makes this possible; the pure Script theorem itself is not new. `script_rank`, `rawNote_exact`, `rawNote_cmp`, `clear_below_epsilon` prove that the entire valid M-free class has an exact executable NONote Cantor-normal-form rank and exact comparison. All these ranks are below ε₀. Together with the existing pure forest spectrum this gives the full range [0, ε₀) on the M-free class. The earlier finite higher-order state evaluator remains an independent general denotational law and might help with richer operators, but the weighted Script compiler is preferable for actual comparison on this domain.

`DotCrossRootJunkNamedClear`: `noteFor` returns exactly on valid M-free raw tapes (decidable finite predicate); `compareClear` gives exact comparison, and `clearName` converts the computed NONote to the existing term/walk naming system, with soundness and eventual halting. `nameClearOrR` preserves all earlier CompositeInput/AllW cases. Thus the deletion-bearing M-free part of CROSS-ROOT is no longer an open limit rule, and its ranks do not depend on finding a deletion-free normal form.

**Lean-checked.** `DotCrossRootJunkUnion` and `UnionHalt`: the disjoint old domains (CompositeInput and AllW) and the new entire M-free class are now closed together under arbitrary finite recursive compositions of the existing *sound* raw isolated sum, isolated ω-pointer and unary raw-call rules. `UnionInput` is the exact inductive domain; `unionComp_sound`, `unionComp_ev`, `UnionInput.ready`, `unionName_halts`, `unionName_cmp` are checked. There is no scan over Gödel numbers of derivations: recursive depth grows with budget. AllW's leaf budget is taken from the fixed depth, so the result of each finite depth stabilizes as arithmetic fuel grows, including the mixed cases. This addresses the ROADMAP's specific 'closing the two classes together under sums' gap. It does not enlarge the sound limit clauses to arbitrary interacting M-bearing bodies.

Absolute checker receipts (all exit 0):
'LogicUnity.CrossRepo.DotCrossRootJunkWord.script_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.rawNote_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.rawNote_cmp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.clear_below_epsilon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.noteFor_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.compareClear_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.clearName_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.clearName_halts' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.nameClearOrR_halts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.unionComp_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.unionName_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.unionComp_ev' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.UnionInput.ready' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.unionName_halts' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.unionName_cmp' depends on axioms: [propext, Classical.choice, Quot.sound]

No sorry, no native_decide, standard axioms only. Remaining: general M-bearing cones (especially non-isolated ω-pointer bodies), general limit comparison below H outside this recursive union, and the full rank calibration. The M-free class cannot by itself solve width-six calibration because its entire spectrum is [0, ε₀) and ranked width-six tapes far exceed that.
