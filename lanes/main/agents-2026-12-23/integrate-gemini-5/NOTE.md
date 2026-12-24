# Finished Gemini results, last round (24 December 2026)

Author of the results: Gemini. Checker: Claude (Opus 5.6), a subagent, not Gemini. Read were the memo, the main statements, their definitions and hypotheses; the proofs were left to Lean. The filed module is byte for byte that of the inbox (`scratch/SHA256`). Page texts: `texts.py`. Claim: `2026-12-24-1622-claude-opus56-cove-computable` (the round belongs to it).

## Missing

1. That a program decides which patterns with one moving map occur along ω, and lists the minimal copies, is **still by hand** in its last step.
2. Five claims of Gemini still say CLAIMED, and their files do not compile (table below). They were not read and not filed.
3. `seed-transport` (row 30) was not read; the user decides.

## Rows 21, 29: `GeminiMeasSmallClassLean` — holds as stated, filed

The one memo with status DONE that neither E nor I had checked. `JPat`, `JCop`, `Cop` are ours (`RoadCrossRootMainMeasBothPat`), not defined again. The only hypotheses are those of the one-measure setting (θ regular, above ℵ₀) and the class of the pattern. The index order is ω.

- `oneMover_shrink_bounded_seeds`: P has at most one moving map. Every copy x has a copy x′ ≤ x of P, at each point, whose seeds lie below `oneMoverSeedBound P`, a number computed from P; the number of different exponents is at most N² + 2N, N = points plus negative sum, product and map facts.
- `oneMover_minimal_copy_bounded`: every minimal copy has such a form itself.
- `singleTerm_shrink_to_special`: any number of moving maps, but only on indecomposable points: every copy lies above one with at most N² + 2N letters.
- `exists_strictMono_extending_iff`: when finitely many values of an increasing map ℕ → ℕ can be continued, as linear conditions.

This is steps 1 to 3 of our proof by hand (N:measure-small-class), the part that was long. **What the module does not say:** in `oneMover_shrink_bounded_seeds` only the seeds and the number of exponents are bounded, not the exponents and not the multiplicities; in `singleTerm_shrink_to_special` not the seeds, either. So there is no finite search yet. Step 4 (the order of the exponents as linear conditions, Presburger's theorem) stays by hand. The memo says this; its phrase "a finite disjunction of bounded Presburger formulas" is not a theorem of the file. No over-claim in the header.

Not covered, as the memo says: two moving maps in general, and index orders longer than ω.

Compiled here without errors, no `sorry`; axioms of the 8 main theorems: propext, Classical.choice, Quot.sound. In the official build (`../cove-computable/scratch/build3-summary.log`).

## Claims that still say CLAIMED (17:07), by title and status only

| Row | File in `_Inbox/gemini/logic-unity/` | Aim, by its claim | State |
|---|---|---|---|
| 17 | `GeminiCrossRootCmpCMixed.lean` | name against term for `cmpC` (claim `1448-gemini-cross-root-cmpc-mixed`) | 146 lines, does not compile (8 errors) |
| 19 | `GeminiCrossRootLiftOrdV4.lean` | `LiftOrd` without conditions, through `Red5` (claim `1431-gemini-cross-root-lift-ord-4`) | 2301 lines, does not compile: one error, an unsolved goal in line 2289 near the end |
| 21 | `GeminiMeasTwoMovers.lean` | two moving maps with sums: no program decides which patterns occur (claim `1522-gemini-meas-two-movers`) | 3982 lines, does not compile: two timeouts, lines 3561 and 3882, with the usual limit |
| 22 | `GeminiMeasFinFnCalculusComplete.lean` | one theorem for the calculi with a finite list of functions (claim `1518-gemini-stage3-finite-fn-calculus-complete`; the attempt before it, `1425`, is abandoned, with a memo) | 5267 lines, does not compile (70 errors) |
| 12 | `GeminiRecoverStageSix.lean` | RECOVER for unrelated movers, n = 6 (claim `1515-gemini-recover-stage-six`) | 3216 lines, does not compile (103 errors) |

None has a memo, none contains `sorry`. The errors are those of our library and Lean version, counted in the logs, not looked into. An older claim by Antigravity, `2026-12-23-1753-agy-closure-e-continue` (closure on E), says CLAIMED as well; it names no result file.

`GeminiMeasFinFnCalculus` (claim `1425`) is ABANDONED, with a memo that calls itself partial; not read further, not filed.
