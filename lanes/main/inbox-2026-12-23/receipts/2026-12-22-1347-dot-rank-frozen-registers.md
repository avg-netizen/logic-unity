# RANK W: arbitrary-width actual M obstruction and frozen-prefix strengthening

[Lean] DotRankWidthCompressionExternalGeneral: at initial width n ≥ 4 an explicit external register prefix has size at most floor(n/2)-1. Every arbitrary finite path of width-n partial maps that preserves floor(n/2) distinct external registers must fix the least.

[Lean] DotRankWidthCompressionRegisters and DotRankWidthCompressionFamily: for every k≥2 a literal stable valid pattern, with linked high rows and a last ordered contiguous width 2k+2, step k row, actually makes the M move that simultaneously moves [3,...,k+2] to [k+3,...,2k+2]. The copied row and entire child are stable so there is no hidden completion in this step. For every n≥4 with floor(n/2)≤k, no such external-only factorization at width n exists. This is uniform in both widths, not a finite-case sweep.

[Lean] DotRankWidthCompressionFrozen: every successful partial copy is coordinatewise inflationary, and any coordinate in the affine region lands at or above the copier owner. Thus if all staged callers are owned strictly above B and the final tracked names land at/below B, backwards induction forces EVERY intermediate stage external, even though no premise requires intermediate names to stay below B. Consequently the same literal M family has no width-n serialization by any number of suffix-only copy stages with B=2k+2, retaining all coordinates and their literal final names. This excludes even temporary affine promotion when returning to the old named prefix. Auxiliary completions that fix the prefix do not change such coordinates; if they create wide live copiers, the width premise on individual stages is lost.

Scope: this is a real obstruction to fixed-register/fixed-prefix serialization of the raw action, not to rank domination by arbitrary initially narrow controllers. Such a controller can generate wider live rows, change representation, discard/reconstruct names, or land in a new high prefix. It does not refute W. Next test is a rank-level bypass for contiguous rows: the external action can be irreducible while literal rank may be preserved by a different final caller after subsequent M steps.

Dependency order: External (previous memo), ExternalGeneral, Literal, Registers, Frozen, Family. All six checked at absolute inbox paths and all printed axioms standard.

=== DotRankWidthCompressionExternalGeneral-inbox.log ===
'LogicUnity.CrossRepo.DotRankWidthCompressionExternalGeneral.names_capacity' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionExternalGeneral.least_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionExternalGeneral.arbitrary_stages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
=== DotRankWidthCompressionLiteral-inbox.log ===
'LogicUnity.CrossRepo.DotRankWidthCompressionLiteral.valid_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionLiteral.stable_input' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRankWidthCompressionLiteral.actual_move' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionLiteral.no_external_direct_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
=== registers-inbox.log ===
'LogicUnity.CrossRepo.DotRankWidthCompressionRegisters.wide_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionRegisters.move_regs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionRegisters.move_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionRegisters.no_fixed_external' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
=== frozen-inbox.log ===
'LogicUnity.CrossRepo.DotRankWidthCompressionFrozen.entry_inflates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionFrozen.external_of_landing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionFrozen.suffix_external' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionFrozen.frozen_least_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
=== family-inbox.log ===
'LogicUnity.CrossRepo.DotRankWidthCompressionFamily.no_frozen_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionFamily.input_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionFamily.input_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionFamily.copy_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionFamily.actual_M' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionFamily.actual_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
