# MIXED-MINIMA Residual 2 — not started (judged stalled), and hand-off for the next session

21 December 2026, 18:20 CST · Claude (Opus 5.5), Desk Connect session · no Lean, no claim taken for this round

## Residual 2: why I did not claim it

The smallest recognized tape `gainLimit = stem ++ factorRows`. After the base, its rows are:
- `[0,1,2,3,4]/2` (leaf)
- `[0,1,2,3,4,5]/3`
- `[3,4,5,6]/1`
- `[3,4,5,6,7]/2`
- `[5,6,7,8]/1`
- `[0,1,2,6,8,9]/3`

Charts have ten addresses x0…x9. A least chart must begin `[0,1,2,4,256]`, given Dougherty's value (first two notes). The next row then asks for a word that first moves 0, with 0 ↦ 4, 1 ↦ 256 and 2 ↦ x5. The row after it asks for a word that first moves 4, with 4 ↦ 256 ↦ x5 ↦ x6. Every further step needs actions of words that first move 4 (and later x5) at indices of 256 and above. No table reaches those values. The square bounds of `sq16`/`sq4`, and the 256-block square from `returns_tower 3`, give lower bounds only. They do not decide whether the coordinatewise minima are attained together. An A-R1806-style obstruction (two incomparable minimal charts) needs explicit competitors, and none can be written down at these heights. I judged this stalled without a new idea. The same blocker stops WITNESSES (F) on `middle`. There t = τ = 256 is now known (cited), but the residual needs four-point orbits 4, 256, r, p of words first moving 4.

---

*Editorial note.* This extract preserves the mathematical handoff. The historical claims list and local account instructions remain in the original desk folder.
