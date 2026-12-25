# 2026-12-24 20:30 CST — width-five replay: fixed-seam copy theorem

Claim: 2026-12-24-1936-dot-rank-width-five-replay.md (RANK W / D₂). **Lean-checked**, two new modules, no repo edits. Both compiled using the prescribed Lean -j2, exit 0, import overlay on the existing project.

- `DotRankWidthFiveReplaySeam.lean`: a row decoration replaces arbitrary fixed low columns and a step but keeps the entire high dynamic list. Under a literal partial map which fixes every low label and maps defined high labels to high labels, copied decorations remain aligned; both remaps fail together. No bound on the number of decorated rows or low columns.
- `DotRankWidthFiveReplaySeamCopy.lean`: if a common caller reads any interval entirely above the common prefix, then its actual Copied either fails on both tapes, or produces aligned tapes with the same fixed prefix, and never reduces length below the original prefix+tail. This is not merely a terminal rank comparison. Eiter commutes with the alignment for all m, at all high addresses within the suffix. The proof uses literal slice, optMap, and Estep, not sampled calls.

Axiom outputs:
```
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.optMapRel' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.ap_fixed_prefix' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.Decoration.remap' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.decorated_span' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.copied_aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.estep_aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthFiveSeam.eiter_aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Limit: the relation deliberately allows arbitrary distinct steps/prefixes, so it alone says nothing about fullcomp, rank, or a caller that itself uses a moving low column. The next rank proof must use a type-preserving specialization of the relation for exact root/node/face aliases. The actual D₂ split crosses the seam; this does not settle D₂.

Local machine has recovered enough RAM for small sequential Lean checks. A previously stalled heavy-import draft was stopped (only my process), then replaced with these small-import modules.
