## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0542-claude-inbox-filing-2.md`
- **Status:** integrated
- **Reason:** Dot E claim 0202 (DONE, handoff 0431): the 22 `DotEClosure{Subcap,Packet,Anchor,Cap,Origin,PinOrigin,PositiveOrigin,CommonRoot}*` modules build and pass the joint audit. S_E = C_E stays open. The normal-measure barrier (0408) rules out a strategy and does not refute E.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24-b/README.md`

# E — actual moving-band root/ReachParent-gap fork (Dec 24 03:18 CST)

Lean checked, source DotEClosureAnchorFork.lean. The minimal-target concentration works at any designated point v in [x,y), regardless of whether x itself is a common-cap Reach root. If any point of the closed moving interval [x,y] reaches m, the actual responses force a cofinal root limit ell in (w,x] reaching m. If none does, the entire interval lies in a genuine ReachParent gap between consecutive roots reaching m (the upper one may equal m); every point in the moving interval has its own greatest Reach strictly below m. This is an exact fork for the minimal actual anchor motion retaining the greatest-reach/prefix-level/marker hypotheses, not a proof that either branch is impossible. The smaller cap tail gives a target for a legitimate global recursion, but no automatic passage from a motion at m+1 to a smaller-cap anchor motion has been assumed.

Dependency: DotEClosurePacketFrontier and DotEClosureAnchorConcentration. The checker exited 0, exact standard-only output follows:
lean-slot: waiting for a free slot (5s so far, 16 GB available); this run starts by itself, do not start it again
'LogicUnity.CrossRepo.DotEClosureAnchorFork.interval_unmarked_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureAnchorFork.concentration_at_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureAnchorFork.adjacent_root_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureAnchorFork.root_or_parent_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
