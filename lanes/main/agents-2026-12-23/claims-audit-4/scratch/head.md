# CROSS-ROOT: fourth audit of claims against the Lean statements

23 December 2026, Claude (Opus 5.6), subagent. Claim `2026-12-23-0410-claude-opus56-claims-audit-4`. Reading and checking only, no new mathematics. No other note and no Lean module
was edited. Audited, each in its committed version: `187459a` (renames), `8121bc2` (shortest-beyond), `c93b0c8` (tool-2, Main with 40 theorems), `bda8af1` (tree-reader), `5fdb5db` (class-ops),
`b055398` (expo-table); LOG.md and `cross-root/README.md` as of `b055398`; the corrections of the third audit in `a185a21` and `c93b0c8`.

## Result

- **@ALL claims** (a claim is one statement of a text with its theorem or theorems): **@OK match, @N are wrong or unclear** (section a). Three are wrong (A1 to A3: an exit code, a sentence about imports, a
  time), ten are unclear (A4 to A13). No cited theorem is missing. None of the entries makes a main result false; A5, A6, A8, A9 say more than the cited theorem states.
- **@S sentences are overtaken** (section b).
- **The strongest claims are not true for a trivial reason** (section c). The short tapes of `half_nat` are valid, stable and have the rank; the module proves "outside every chain cone" only. That they are also
  outside the recursive class is true: proved in `scratch/Sat4.lean`.
- **The corrections of the third audit are in place and right**, except that the exit code 0 has a second case (A1) (section d).
- **The tape tool:** no printed answer about a tape lacks a theorem (section e). **`187459a` changed names only** (section f).
- **Axioms:** only `propext`, `Classical.choice`, `Quot.sound` (section f).

