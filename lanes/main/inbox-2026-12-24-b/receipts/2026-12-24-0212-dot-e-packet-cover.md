## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0542-claude-inbox-filing-2.md`
- **Status:** integrated
- **Reason:** Dot E claim 0202 (DONE, handoff 0431): the 22 `DotEClosure{Subcap,Packet,Anchor,Cap,Origin,PinOrigin,PositiveOrigin,CommonRoot}*` modules build and pass the joint audit. S_E = C_E stays open. The normal-measure barrier (0408) rules out a strategy and does not refute E.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24-b/README.md`

# The weaker maximal family really needed by E
Lean checked. PacketCover excludes a PinInterval based at an active point u below the protected boundary only when it has a strictly farther reachable point. It is pointwise, hence closed under arbitrary unions of prefixes. Original CofinalCover implies it. Ordinary interval extension at a sealed piece extends it; strict-subcap native prefixes extend it too, including GlobalGap points. The active-base finite exclusion/ActiveLevel proof uses just PacketCover. MaxPacketCover exists in a gap, is a nonstep limit, and its no_seal theorem holds with no original exact-cap cover. This is the appropriate weakening for the maximal-family consumer; unlike a definition phrased as one finite uniform guard, it is genuinely limit-stable.

The remaining integration is to replace original FarRoof/MaxCofinalCover dependencies by this weak family (not falsely assert full old cover). The decisive remaining local E issue is Residual A, not exact-cap immediacy. This module and the preceding strict-subcap sweep compile, standard axioms only. No repo edits.

## Axiom output
'LogicUnity.CrossRepo.DotEClosureSubcapCover.cover_to_packet' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapCover.PacketCover.extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapCover.PacketCover.exclude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapCover.PacketCover.of_subcap_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapCover.MaxPacketCover.exists_of_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapCover.MaxPacketCover.no_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
