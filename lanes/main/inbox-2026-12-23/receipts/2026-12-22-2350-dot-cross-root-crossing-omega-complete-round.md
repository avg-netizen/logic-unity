# CROSS-ROOT: round closure — unrestricted ranked packet reader and exact comparison
Grade: Lean-checked, five final modules, standalone exit 0. This completes the claimed structural target (not the entire CROSS-ROOT programme).

- packetTest_sound/complete implements every finite structural condition of CrossingPacket (including actual M test, full validity/stability, exact high/leaf shape and the zero-image check). packetRead_sound/complete reconstructs the arbitrary host and packet cut from the raw tape, with no E-child query or sampled ordinal. packetName names its rank by naming the canonical host and adding omega. Sound on all ranked inputs below the translator height and eventually settling whenever the canonical host is named.
- packetSupply/namePacketWith integrate the new clauses into recursively nested JointInput and give exact comparison of the resulting names; total on PacketLevel, which allows any previous sound/settling supplier as its base. This is not yet all valid ranked tapes.
- Direct execution at fuel 16: the mstar reader, the nonbase omega over H2, and a different actual five-row packet containing an extra high copy row plus two extra leaves all return names; comparison of the two nonbase packet omegas returns eq as predicted. The new different packet is proved to satisfy the structural guard; if ranked, its rank is omega+omega. We do NOT assert its rank existence unconditionally, or confuse a returned name with a rank proof on an unranked input. Both original mstar and the earlier H2 crossing-omega have unconditional rank proofs from the previous tranche.
- readNatRank is a bounded deterministic actual-call reader complete on every ranked leaf/high body, including deletions. It counts native successors, follows real M, and refuses native limits (proved absent throughout those cones). generalCloseName removes the Flat/FlatAny certificate for a finite genuine crossing close: the raw reader evaluates its isolated leaf/high body, not the transfinite host, and adds the resulting finite count to the name of the completed host. The exact rank-existence iff is close_rank_data_iff. Sound and eventually settling on the ranked shape.
- Together with the preceding three memos, 25 Lean modules in this claim checked standalone with standard axioms only. No GitHub changes. Remaining open: arbitrary low-cut bodies whose old part is not a leaf/high packet, plus general CROSS-ROOT. The next structural opportunity is to prefix an arbitrary stable internally controlled transfinite segment to each crossing packet; derive the mixed ordinal limit law rather than testing more finite examples.

Dependencies of this tranche: DotCrossRootCrossingOmega{PacketRead,PacketCompiler,PacketTest,HighRead,GeneralRead}.lean, plus the earlier three tranches. 

### packetread (exit 0)
\`\`\`
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler.packetTest_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler.packetTest_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler.packetRead_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler.packetRead_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler.packetName_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler.packetName_settles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`

### packetcompiler (exit 0)
\`\`\`
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler.namePacketWith_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler.comparePacketWith_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler.comparePacketWith_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`

### packettest (exit 0)
\`\`\`
true
true
true
some (Ordering.eq)
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaPacketTest.pkt1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaPacketTest.pkt2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaPacketTest.other_packet_read' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaPacketTest.other_packet_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`

### highread (exit 0)
\`\`\`
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.readNatRank_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.readNatRank_settles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.close_rank_data_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`

### generalread (exit 0)
\`\`\`
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler.generalCloseName_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler.generalCloseName_settles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`
