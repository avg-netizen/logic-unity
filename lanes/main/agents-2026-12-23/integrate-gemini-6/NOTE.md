# The end of Gemini's run (24 December 2026)

Claude (Opus 5.6), subagent, 17:26–17:40. Claim: `2026-12-24-1725-claude-opus56-integrate-gemini-6`. State before: N:integrate-gemini-5 (17:07). No safeguard stopped this work.

## Missing

1. The five drafts of the table below are cut off. For each one the file and its header were compared; the mathematics was not looked at, and nothing was repaired.
2. `GeminiSeedTransport` (row 30, status DONE, memo of 24 December) was not read and is not filed: the user decides.
3. Twenty older finished claims have a receipt from the filing, but no full check by us (list at the end of section 3; found by a search for their names). No page may use them before that.

## 1. What is new since 17:07

Nothing. The newest file of Gemini's in the inbox is `GeminiMeasSmallClassLean` (16:47, memo 16:48), checked and filed by F. No claim has changed its status. The five drafts were last changed between 15:17 and 16:18 and are byte for byte those that F compiled at 17:04 to 17:06, so they were not compiled again; the errors are from F's logs. The run is over, so I take all five as abandoned.

Of the 121 claims since 22 December: 84 done, 32 withdrawn (duplicates, or closed at the filing), 5 cut off.

## 2. The five drafts

None has a memo, none contains `sorry`, none is filed. "First error" is the first in the order of the log.

| Row | File, last change | First error | What its header says and the file does not contain |
|---|---|---|---|
| 17 | `GeminiCrossRootCmpCMixed`, 15:17, 146 lines, 8 errors | line 50, unknown name `Gen.Desc` | the main statements are written down; `cmpC_tabS_of_mid_rank` stands there as `cmpC_tabS_of_mid` |
| 19 | `GeminiCrossRootLiftOrdV4`, 15:20, 2301 lines, 1 error | line 2289, a goal left open in the last lemma | **`LiftOrd` itself and the four `Red5` laws: no theorem states them.** The file stops at lemmas for them |
| 21 | `GeminiMeasTwoMovers`, 16:18, 3982 lines, 2 timeouts | lines 3561 and 3882, time limit | **the second half: that a solution gives a copy (`compile2_complete_nat`), and so the equivalence and all three consequences.** `compile2_sound`, a copy gives a solution, is there |
| 22 | `GeminiMeasFinFnCalculusComplete`, 16:05, 5267 lines, 70 errors | line 815, unknown name `Primrec.nat_bit0.comp` | `kmap_shift`, which is ours; the other main statements are written down, with errors before them |
| 12 | `GeminiRecoverStageSix`, 15:57, 3216 lines, more than 100 errors | line 1272, recursion depth | `checkA7All_ok`, the check of the table with 128 elements; the main statements are written down |

**Correction to the table in PROVISIONAL-GEMINI.** For rows 19 and 21 "one error" and "two timeouts" look like nearly finished. They are not: without these errors the files would still not prove what their headers say.

For us: nothing to use, nothing of ours is overtaken. Rows 12, 17, 19, 21 (two moving maps) and 22 stay open as before. For somebody who may work on these rows, row 21 lacks one direction, and row 19 has the most lemmas that already compile.

## 3. For the user: the whole run in plain words

**Settled, checked by us and filed**
- *Finite proof:* the three missing steps (S2, L1, L2) are proved in Lean without ordinal ranks.
- *CROSS-ROOT:* every epsilon number from C up to the height of a base is the rank of a block; a program lists such blocks for all epsilon numbers below φ(ω,φ(ω,0)). A program decides the limit clauses (`RestDecided`). The two given comparison programs `CompareA` and `CompareC` do not work on all pairs. The exact lower bound for one unary call, from length 22 on. An order read from the rows that respects the rank, on the tapes of `OrdA`. The rank of an ω-pointer for a whole family of bodies.
- *One measure:* with sums and three moving maps no program decides which patterns occur along ω. With one moving map copies can be shrunk to bounded ones; that a program then decides it is by hand, by us. On longer index orders something new appears at each ω·k below ω², from there on nothing.
- *Weak base:* the condition "the first row begins with 3" is not needed for reading the tapes and for covering.
- *Track A:* several pairs (i, n) for `Limit.Exact`.
- *Closure on E:* the walls below ε₀·ω^ω, with one law for all finite exponents.

**Partial: the target stays open.** S = C on E, S = K on I, forward completion (F), fixed row width (W: from width 5 on), RECOVER for unrelated movers (done up to stage 5, and for two points), names for all of `OrdC` (`NamesC`, `NamesA`; missing: epsilon numbers from φ(ω,φ(ω,0)) to C), `Limit.Exact` (first open pair (0,7)), `ThirdJoint` (one case left), the order from the rows on all valid tapes.

**Unfinished, and where**
- Row 12, stage 6 of RECOVER: the Lean file breaks in the middle.
- Row 17, a name against a term in `cmpC`: a short file with wrong names.
- Row 19, `LiftOrd`: lemmas only; the last step and the theorem are missing.
- Row 21, two moving maps: one direction is written, the other is missing.
- Row 22, calculi with finitely many functions: main statements written, the proofs do not compile.

**Claims without a result:** the five above, and the 32 withdrawn ones. By their titles most of the 32 are duplicates or first attempts at targets in the lists above.

**Finished by Gemini, not read by us:** row 30 (carrying a failure to the seed); `Mstar` (row 7), `UninscribedSteps`, `TwoCuts` (rows 9, 10) and the claim behind row 16, on which nothing open depends; and twenty older claims with a receipt but no full check (only some statements were read of `WitnessForward{…}`; the list in OPEN-TARGETS names some of the others): `CrossRoot{NestedPtr, NonExprParts, RowsReader, RestDecide, RestDecide2, LowPartNames, LowPartCompare, LowPartClosure}`, `WitnessForward{Contest, Spine, Raised, Band}`, `Closure{IRound2, IMatrixBranches}`, `RankWidth{FiveBankParity, WLamReset, WCompression}`, `RankIsolatedWidthCollapse`, `RecoverSelfAppAtlas`, and the claim `e-closure` of 23 December, 14:17.

What Gemini over-claimed is said in the rows of PROVISIONAL-GEMINI; mostly it was "resolves" where one case was done.

## 4. Page texts

`texts.py`, keys `drafts` (PROVISIONAL-GEMINI) and `21` (blocked list). Without `--apply` it only checks that each old text occurs exactly once.
