# RANK W: exact pruning and the live-external-width bound

[Lean] DotRankWidthCompressionContiguous: an arbitrary-width contiguous high row with a singleton donor that is an immediate-predecessor native link makes one actual M move to the immediate-predecessor native link at its own address. Exact rank equivalence, not a simulation of every named coordinate. This gives a rank-level bypass of the frozen names obstruction in the stated geometry.

[Lean] DotRankWidthCompressionColumns: represent an ordered row by aligned source/receiver pairs A, separator J (0,1,2 entries), and ownership pair. The selection keeps two leading pairs and precisely those additional pairs whose source occurs in the live list. The row is a valid ordered subrow, with exactly the same cutLo and cutHi, own and next; its successful partial application on any live name is unchanged.

[Lean] DotRankWidthCompressionPrune: when the live list is taken from the real donor interval of the terminal caller, the physical copied output is exactly unchanged (same rows, same addresses), hence M output exactly unchanged, including ALL completion work. A high terminal row and its pruning have exactly equivalent HasRankRaw at every ordinal. No rank assumption.

[Lean] DotRankWidthCompressionPruneBound: original stable input remains stable under column pruning, including odd-row gaps, because parity and both cuts are kept; every valid Qi row decomposes into the rig representation. Width of the pruning ≤ 2 * number of distinct live names + 8.

[Lean] DotRankWidthCompressionLiveBound.terminal_compress: replace ANY syntactically valid high terminal caller over a valid prefix, assuming stable input and successful ordinary copy, by a valid stable terminal row of width ≤ 2 * |distinct live EXTERNAL names| + 8. Here "external" means at or above old head, strictly before affine cut. All names below head and names in the affine region are excluded from this count. Literal Copied and M outputs equal, and rank equivalence for every ordinal. If fewer than two source pairs originally, keep row unchanged (width ≤6).

Scope/next: this is exact terminal compression, not yet static arbitrary-tape compression. The register obstruction from the previous memo shows that the external count can be unbounded and cannot be serialized if all caller owners stay above the final frozen coordinates. Need a dynamic representation that can actually promote/reconstruct registers, or a rank-dominating controller that need not reproduce those exact names. Next quantify necessary width for same-copy same-cut replacements and test naturality of pruning under affine copies; no further isolated lower-rank examples.

All imports in dependency order: Contiguous, Columns, Prune, PruneBound, LiveBound (preceded by the preceding round's delivered modules). Absolute inbox Lean checks:
=== contiguous-inbox.log ===
'LogicUnity.CrossRepo.DotRankWidthCompressionContiguous.contiguous_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionContiguous.link_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionContiguous.contiguous_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionContiguous.contiguous_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
=== columns-inbox.log ===
'LogicUnity.CrossRepo.DotRankWidthCompressionColumns.pair_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionColumns.external_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionColumns.selected_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionColumns.selected_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionColumns.selected_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
=== prune-inbox.log ===
'LogicUnity.CrossRepo.DotRankWidthCompressionPrune.same_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionPrune.selected_copy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionPrune.selected_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
=== prune-bound-inbox.log ===
'LogicUnity.CrossRepo.DotRankWidthCompressionPruneBound.width_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionPruneBound.selected_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionPruneBound.as_rig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
=== live-bound-inbox.log ===
'LogicUnity.CrossRepo.DotRankWidthCompressionLiveBound.source_external' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionLiveBound.external_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionLiveBound.terminal_compress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
