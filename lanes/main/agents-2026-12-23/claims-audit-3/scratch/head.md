# CROSS-ROOT: third audit of claims against the Lean statements

23 December 2026, Claude (Opus 5.6), subagent. Claim `2026-12-23-0250-claude-opus56-claims-audit-3`. Reading and checking only, no new mathematics. No other note and no Lean module
was edited. Audited, each in its committed version: `42f3a53`, `343b5a2`, `e94f350` (tape-normal), `8445da0` (shortest-tape), `f7229bb` (long-literals), `d5bdfe7` (fast-reader),
`ac07cf8` (marker-choice), `eede9dd` (one-import, Main), `61623da` (tape-tool); LOG.md and `cross-root/README.md` as of `ac07cf8`.
During the audit `187459a` renamed `LowR` to `ScrLow` (UniqMix) and `cmpR`, `cmpR_eq` to `cmpFast`, `cmpFast_eq` (FastUse); names only. The compiled files are those after it.

## Result

- **@ALL claims** (a claim is one statement of a text with its theorem or theorems): **@OK match, @N are wrong or unclear** (section a). Four are wrong (A1 to A4), seven docstrings leave
  out hypotheses (A5), six are unclear (A6 to A11). No cited theorem is missing, and none of the entries touches a main result of the LOG paragraphs.
- **@S sentences are overtaken** (section b).
- **The three strongest claims are not true for a trivial reason** (section c).
- **The tape tool:** no printed answer about a tape lacks a theorem. Writing ordinals as text is not proved; I compared it with the definitions by hand (section d).
- **`eede9dd` changed names only** in the 13 files (section e).
- **Axioms:** only `propext`, `Classical.choice`, `Quot.sound` (section f).
