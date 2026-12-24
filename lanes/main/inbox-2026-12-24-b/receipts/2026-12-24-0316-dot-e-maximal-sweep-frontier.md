## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0542-claude-inbox-filing-2.md`
- **Status:** integrated
- **Reason:** Dot E claim 0202 (DONE, handoff 0431): the 22 `DotEClosure{Subcap,Packet,Anchor,Cap,Origin,PinOrigin,PositiveOrigin,CommonRoot}*` modules build and pass the joint audit. S_E = C_E stays open. The normal-measure barrier (0408) rules out a strategy and does not refute E.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24-b/README.md`

# E — exact maximal-sweep failure frontier, Dec 24 03:16 CST

Lean checked. Given the terminal seed supplied by any strict E gap, a maximal swept cut exists (arbitrary lengths and limits). At that cut there is an actual strict pin with an immediate roof and a greatest Reach cap. Every non-pin gap can be absorbed; every other field of the next SubcapNativePiece is now supplied. The only failures are (1) StrictPinFailure: an actual long native pin strictly below the new cap; or (2) AnchorResidual: the actual marked successor-of-cap motion including greatest reach and the no-earlier-target condition. Any (1) reflects into an exact-cap long pin in a specific old swept piece. It does not suffice to forbid arbitrary exact-cap pins in outer base exclusion; construction has this precise remaining reflected obstruction. Do not read as full E proof.

No unnecessary long-roof truncation was used: a long DirectPin can be shortened to the successor of its target via existing pull, but cannot in general be shortened to an arbitrary long common roof by E.weaken alone.

Dependency: DotEClosurePacketSweep. Absolute-file Lean exit 0. Axiom output:
/var/tmp/dot-e-subcap-dec24/DotEClosurePacketFrontier.lean:157:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotEClosurePacketFrontier.strict_failure_reflects_exact_cap`:
  B
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit B in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'LogicUnity.CrossRepo.DotEClosurePacketFrontier.maximal_native_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosurePacketFrontier.extend_piece_or_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosurePacketFrontier.terminal_forces_real_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosurePacketFrontier.strict_failure_reflects_exact_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
