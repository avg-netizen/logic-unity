# CROSS-ROOT — decidable recognition of the whole M-free cone

**Lean-checked.** `DotCrossRootJunkBlocked.blocked_iff` gives the exact failed-copy criterion on a valid non-base last row: either the lower copy cut is 0 or there is an actual earlier row in the copied interval containing a pin that lies between the target row's head and lower cut but is missing from the target. The source bound rules out a failure above the upper cut.

`DotCrossRootJunkCertified.blocked_insert` proves every such witness survives arbitrary shifted insertion. The external case keeps the pin unchanged because it is strictly below its witness source; the internal case transports both the row and missing pin. This works even when the copy interval straddles the insertion boundary. Genuine successor/pointer nodes stay nodes. This yields the invariant `Certified`, not a search through arbitrarily many copies.

`DotCrossRootJunkClearCheck.clear_iff_prefixNonM`: on every valid raw tape, its entire literal call cone is M-free iff every literal non-base prefix has a case other than M. Forward: every valid prefix is actually reachable, by accessibility and the prefix-preserving property of non-transient calls. Reverse: the static source-pin certificate survives every E child and every deletion/successor truncation. `noMOK` is a finite Boolean check; `compileState` is a real raw-input compiler, returning exactly on the valid M-free class and with checked rank semantics. It does not assume no deletions, stable-prefix constraints, a bound on row widths, or a rank hypothesis.

This closes the recognition gap of the preceding 1905 memo. Further: the existing pure Script compiler `PointerCoverEvaluate` had a rank calculus for pure node words. A better route is now being checked using its *general exterior-environment* law with weight zero on the colored deletion marker, rather than relying on the new higher-order state expression for comparison. That would produce actual Cantor normal forms below ε₀ for the entire M-free class. The older pure Script theorem is pre-existing, not claimed as new; the weighted arbitrary raw M-free extension is the target.

Absolute checks exit 0; axiom receipts:
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootJunkBlocked.lean:62:29: warning: 'omega' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootJunkBlocked.lean:62:29: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
'LogicUnity.CrossRepo.DotCrossRootJunkWord.blocked_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.blocked_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.certified_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.certified_noM' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.certified_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.clear_prefix_reaches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.clear_iff_prefixNonM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.compileState_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkWord.compileState_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
