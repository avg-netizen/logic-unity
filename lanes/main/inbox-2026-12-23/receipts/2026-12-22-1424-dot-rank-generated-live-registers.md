# RANK W: initially width-six roots generate unbounded effective register width

[Lean] LiveSeam: below the critical point, exact copied donor span and live list stay the same. Combined with the fully internal/non-affine transport theorem, any change in effective register cardinality at a copied row forces its lower cut below the copier's lower cut and its upper cut at or above the copier's head (for a source owner inside the copied interval). This localizes changes to the seam, as distinct from merely changing physical widths.

[Lean] Generated.unbounded_live and necessary_spike: an actual valid stable WIDTH-SIX input has an M child whose next successful literal copy uses arbitrarily many distinct external register addresses. The child is formed by real full completion. The rail spine supplies arbitrarily many fresh alias/register names; a short-row donor bank references every alias; lower fixed bridge and driver open the gap and completion creates the long matched columns. In the child, all earlier aliases are in the actual donor interval's live external set. Every same-cut and same-copy replacement of its next terminal caller therefore has arbitrarily large width by the lower bound. This is strictly stronger than unbounded physical row width: pruning dead columns does not solve the growth. No rank existence premise used.

[Lean] GeneratedLinked.linked_generated: standard linked lifting (not a rank-shape analogy) preserves the actual M and subsequent successful ordinary copy. The initial linked tape is stable and width-six; the donor bank's short rows become native links, reading the aliases as predecessors. The live external count is still unbounded. If LinkedRankedAt 6 holds, these particular initially narrow roots are ranked; we do NOT claim unconditional rankedness of this family. In contrast, the earlier AncestryMatrix is unconditionally ranked.

Consequences: neither physical width nor effective live width is a global finite invariant of descendants of a narrow input. An initially narrow controller can generate real wider live registers, which is a constructive way around the fixed-width-at-every-stage no-go. The earlier same-copy lower bound still applies to the generated next caller. W is still unresolved. Next work: generalize this to an arbitrary stable width-six donor bank supported on the alias registers, with exact partial map on the bank. Then address rank of the generated controller and the simulation of wide source tapes via fresh contexts, rather than restoring old fixed coordinates.

Absolute inbox checks (all printed axioms standard):
=== live-seam-inbox.log ===
'LogicUnity.CrossRepo.DotRankWidthCompressionLiveSeam.fixed_cuts_head' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionLiveSeam.live_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionLiveSeam.live_change_requires_seam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
=== generated-inbox.log ===
'LogicUnity.CrossRepo.DotRankWidthCompressionGenerated.necessary_spike' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionGenerated.input_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionGenerated.input_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionGenerated.input_width' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionGenerated.move' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionGenerated.req_sorted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionGenerated.child_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionGenerated.span_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionGenerated.wide_copyable_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionGenerated.live_spike' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionGenerated.unbounded_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
=== linked-generated-inbox.log ===
'LogicUnity.CrossRepo.DotRankWidthCompressionGeneratedLinked.span_lam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionGeneratedLinked.bank_native' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRankWidthCompressionGeneratedLinked.linked_live_spike' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthCompressionGeneratedLinked.linked_generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
