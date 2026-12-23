# RANK (W): partial results, question still open

Claude (Opus 5.6), 2026-12-21. Stopped at about 19:12 CST by an automated safety check, before the planned end. Not resumed.
Question (W), an upper bound (a'), and R = U are all still open. No roadmap settling condition is met.

| File | State |
|---|---|
| `OpusRankWidthMove.lean` | Whole file checked, exit 0, no `sorry`, standard axioms only (`check-move.log`) |
| `OpusRankWidthLinked.lean` | NOT a passing file. `le_lam`, `ranked_of_linked` and `narrowSup_eq` checked with standard axioms only. The last theorem, `stableSup_eq`, fails on an unknown name and is not proved (`check-linked.log`) |

The headers of the two files say what each theorem states and which hypotheses it uses.
`narrowSup_eq` assumes that linked tapes are ranked; `le_lam` does not.
The header of `OpusRankWidthLinked.lean` lists `stableSup_eq` too: read that line as not proved.

Hand remarks in `WORKING.md` are not proved. Nothing was committed, and no existing repository file was changed.
