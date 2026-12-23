# CROSS-ROOT: exact reset and dyadic omega for gap bodies — Lean completion

**Lean-checked:** DotCrossRootZeroOneReset.lean (imports DotCrossRootZeroOneBase, checked in the preceding 0041 receipt). Absolute inbox path standalone /srv/vault/projects/gemini-mcp/bin/lean -j2 exit 0; standard axioms only.

The selected cut K is computed from the literal finite raw prefix scan: canonical H iff any suffix prefix is actually M, else H. All valid gap inputs (no name other than 0,1 or ≥ seam) satisfy this exact result, even on UNSTABLE H:
  HasRankRaw (H++D) x ↔ (∃ fuel, gapRun K fuel (H++D) = true) ∧ HasRankRaw K x.
The scan is invariant on every positive affine repetition of the body. For the native packetOmega over any nonempty valid gap body D (regardless of stability), rank x is equivalent to the selected host K having rank x and every actual dyadic child packetIter H D (2^(n+1)) terminating at K by gapRun. Its exact rank on the ranked domain is thus K's rank, not a new sum or power. The converse is an actual HasRankRaw.lim construction.

This closes the mathematical target specified in claim 0010, with exact rank-existence conditions rather than one-way rank preservation. It does not show all valid gap bodies converge, and the universal I-1 and universal CROSS-ROOT translator remain open. No ordinal numerical samples were asserted. Dependency order Base then Reset. Both standalone exit 0, no sorry/native_decide.

## Axiom output
'LogicUnity.CrossRepo.DotCrossRootZeroOne.gap_rank_selected' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZeroOne.gap_rank_inflated' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZeroOne.gapOmega_rank_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZeroOne.gap_selected_iff_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZeroOne.gapOmega_rank_iff_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
