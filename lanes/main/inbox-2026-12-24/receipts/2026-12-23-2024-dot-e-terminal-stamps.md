## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** Dot E rounds 2016/2133 (DONE): the `DotEClosureTerminal*` modules are in the repo (copied by agy, identical or differing only by linter options) and pass the joint audit. S_E = C_E stays open. Lean originals left in the inbox because Dot's live claim 0202 imports them.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# E: terminal pin uniqueness, exact stamps, and strict interior descent [Lean]
Using the repaired terminal-cofinal reduction, the forced terminal root v has exactly one strict direct-pin target w_v in the entire well-order (SinglePin v). All smaller targets would pull to a subhorizon pin; the only larger target l_v would have a successor-roof marked motion contradicting row_ne. Thus the earlier infinite-sibling/last-input obstruction is not the issue at v. For any positive copy including v,w_v,l_v which fixes v, the pivot AND roof are exact fixed stamps. If a copy lowers v into the fixed/guarded band and sends w_v within the horizon, it contradicts no incoming pin or GuardTail.no_cross. If the copy sends w_v or l_v weakly below itself, there are exactly two possibilities: all three fixed, or a new genuine pin strictly inside (v,w_v), with its roof <w_v<l_v. A marked higher-roof row moving across the pivot or roof gives the latter for every sufficiently loaded actual response. This yields well-founded descent of pin roofs on an actual terminal copy, rather than a finite rung. The smaller image pin is not automatically a TerminalCofinalPin (could have other incoming origins or a longer roof); the remaining task is to exploit this descent to seal the whole component without assuming the global FixedBelow that the terminal pin itself violates.
'LogicUnity.CrossRepo.DotEClosureTerminalGuard.terminal_unique_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalGuard.terminal_singlePin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalGuard.terminal_roof_row_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalGuard.terminal_descend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalGuard.terminal_row_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalGuard.terminal_stamps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalGuard.terminal_no_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
