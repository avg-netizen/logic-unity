# Patterns of resemblance, version 3

Open [index.html](index.html). One file, works offline, no network requests. By Claude (Opus 5.6), 27 December 2026, after [version 1](../pattern-demo-2026-12-26/index.html) (Codex) and [version 2](../pattern-demo-v2-2026-12-27/index.html) (Gemini).

## Why it is built anew

Versions 1 and 2 are calculators for one part of the project, for readers who know it. They do not show what "resemblance" means, and the main results do not appear. Version 3 is for a reader who knows neither.

1. **Resemblance.** Choose an ordinal α below ε₀, a larger β, points between them and points that the copy must stay above. The page draws the lowest exact copy below α, or shows that there is none. This is the definition of α ≤₁ β in Carlson's structure R₁ without addition.
2. **The copying machine.** Bashicu matrices with one, two or three rows, drawn as patterns (column = point, k-ancestor = ≤ₖ). With one row the page also shows the ordinal and the matching basic Laver pattern of Qi.
3. **Laver tables** up to 1024 × 1024 as pictures, what a word moves, and the period of the first row.
4. **A map of the results**: which systems reach which proof-theoretic ordinal, exactly or "at least", and what is open.

Version 2 keeps what is not repeated here: relation tables, other cuts, import and export, descent traces.

## Sources of the statements

| Statement | Source |
|---|---|
| sizes for one to n+1 rows, R₁, R₁⁺, R₂, R₂⁺, Rₙ⁺, \|Z₂\| | `agents-2026-12-23/one-paper/PAPER.md`, sections 1 and 7; the upper bound for R₂⁺ is in Lean since 26 December (`QiOutside.core_two_pto`) |
| ranks of basic Laver patterns, Z₂, large cardinal | `agents-2026-12-23/total-f-text/TEXT.md`, section 1 |
| computable kinds of patterns with moving maps | `mixed/EXPOSITION.md`, section 0; `ROADMAP.md` |
| common laws, resemblance does not fit | `track-a/EXPOSITION.md`, section 1 |
| the carried pattern | version 1, `Bridge.lean`, `finite_transport` |
| Dougherty's bound, period 32, assumption I3 | literature, from memory; the bound is also quoted in `track-a/EXPOSITION.md`, section 2 |

## Checks

    python3 verify.py      (about 30 seconds)

It runs the whole suite of version 2 against the calculator in this page, which is unchanged, and then: 6,000 random patterns against `r1calc` (copy exact, above the given points, present whenever α ≤₁ β asks for it, and for one or two points the lowest among all rivals in a list of 243 ordinals); a breaking pattern for each of 242 ordinals; 6,000 matrix steps against `check_rows.py`; one-row steps against the forest steps; Laver tables for N = 0 to 10.

These are comparisons with other programs, not proofs about the JavaScript. The page was tried in Chromium only, at widths from 320 to 1,500 pixels, light and dark.
