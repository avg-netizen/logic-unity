## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** Dot E rounds 2016/2133 (DONE): the `DotEClosureTerminal*` modules are in the repo (copied by agy, identical or differing only by linter options) and pass the joint audit. S_E = C_E stays open. Lean originals left in the inbox because Dot's live claim 0202 imports them.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# E sweep — arbitrary terminal components absorbed
**Grade: Lean-checked.** Claim 2026-12-23-2133-dot-e-terminal-accumulation.
`DotEClosureTerminalSweepAbsorb.lean`.

- `swept_high_response`: for arbitrary finite support in a high actual row moving within the new component, choose a FixThrough-d response containing that support with the greatest reachable roof fixed, and the new root mapped between itself and the moving source.
- `swept_no_high_pivot_cross`: in such a high row no movement from the left of the unique pivot to the pivot or beyond is possible. The selected response preserves reach from the image of the root to the fixed greatest reach. The unique pivot's ReachParent gap forces the image of the root to be exactly the root, and mapping the strict pin then fixes its pivot by SinglePin. This contradicts the movement.
- **`swept_absorb_terminal`**: whenever a cofinal next root has an immediate pin roof equal to its greatest reach, the whole interval is an AnchoredPiece, with genuine low-immediacy, high-fixedness and a prior anchor. This is valid after an arbitrary-length swept prefix, permits arbitrary nested low immediate pins in the component, and does not assume all earlier roots are pin-free or that this is the first terminal component. Together with anchored_extend_piece and anchored_union, all terminal-pin components may now be absorbed through arbitrary unions.

What is left is genuinely nonterminal pins (literal roof below greatest reach), not recurrence of terminal cases. No equality S_E=C_E claim.

## Axiom audit
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_high_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_no_high_pivot_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureTerminalSweep.swept_absorb_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
