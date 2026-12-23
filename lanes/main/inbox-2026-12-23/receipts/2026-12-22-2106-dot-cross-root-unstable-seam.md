# CROSS-ROOT: exact two-channel rank law through the first M

**Lean-checked (standalone absolute inbox file, exit 0):** `DotCrossRootUnstableOmegaMoves.lean`.
Active claim 2058. No repository edits.

This is a genuine extension of RawFrozenSuffixCopy, which required the old prefix to be stable. For every valid isolated suffix and every valid (possibly unstable) prefix, each literal non-M raw call transports exactly; a successful M transports with exactly the same isolated output suffix but **switches the prefix to its canonical full completion**. Canonical completion of the whole concatenation equals concatenation of the two canonical completions. Proof uses exact per-row splice shifts, confluence, and isolation rather than a heuristic rank under completion. Existing counterexamples show completion need not preserve the rank.

Consequently, for every ranked isolated body there are two optional ordinal gains (a,b), according as the raw call tree reaches the old prefix before a successful M, or exits through its first successful M. Empty channels are distinguished from rank zero. At an arbitrary valid prefix U of rank r (only needed when a is present) whose canonical completion has rank c (only needed when b is present), the exact rank is max(r+a,c+b) with absent summands omitted. This includes all branching, successors, free deletion, and completion. Standalone body rank is max(a,b). Any ranked inflation yields a ranked body even when U is unstable; a present first-M channel really reaches a tape over the completed prefix.

Next: use this uniform law to settle rank existence and arithmetic of unstable omega-pointers. It does not yet supply an algorithm extracting the two gains from arbitrary raw tapes, or close all prime tapes.

## Axiom checks
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaMoves.fullcomp_inflate_prefix' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaMoves.normalize_prefix' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaMoves.normalize_suffix' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaMoves.canonical_inflate' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaMoves.M_context' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaMoves.context_step' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaGain.Gain.present' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaGain.gain_exists' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaGain.Gain.sound' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaGain.erase_ranked_any' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaGain.Gain.reset_reach' depends on axioms: [propext,
