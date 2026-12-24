# explore-1, area C: CROSS-ROOT (reading only)

24 December 2026. Nothing here was proved, changed or claimed. "Gemini reports": the modules are filed, built and audited for axioms by the two filings of 24 December (and the one of 23 December); I loaded eight of them together and printed the axioms of seven theorems (only the three usual ones; `scratch-c/Look.lean`). Their proofs were not read. For blocked rows only statement, author and status were taken.

## 1. Unlocked

For the central statement `MainQuestion`: **nothing**. No report proves or refutes it, or `NamesC`, `NamesA`, `AllRanked`.

One small thing outside the blocked rows is unlocked. `GeminiCrossRootFourRanked` (Gemini reports; claim 24 Dec 0238 DONE) proves `Open.FourRanked` and more: a valid tape whose rows before the last have length at most 4 has rank 0 or 1 (`short_prefix_rank_le_one`). `LeastEps0` ("5 is the least number of rows for the rank ε₀ among all valid tapes") waited for ranks of the tapes with four rows. Evaluated today, not proved (`scratch-c/Four.lean`, `Rk.lean`):

- of the 112 valid tapes with four rows the lemma covers 96, among them all four in `out4` and 12 of the 14 in `long4 ++ open4`;
- of the other 16, all beginning `(0,1,2)(0,1,2,3)(0,1,2,3,4)/2`, our `runRk` (sound: `runRk_sound`) gives 11 a finite rank, at most 4;
- five remain, by last row: `(2,3,4,5)`, `(0,1,2,3,4,5)/2`, `(0,1,2,3,4,5)/3` (in `leaf4`, so they have ranks) and `(0,1,4,5)`, `(2,4,5)` (no rank known).

## 2. Free work

1. **`LeastEps0` by the five tapes.** Statement: no valid tape with at most four rows has rank ε₀; and every valid tape with at most four rows has a rank, except perhaps two named ones. Serves: section 7 of the exposition (least length, tapes without a rank); it widens, and removes no obstacle of `MainQuestion`. First step: a module with `short_prefix_rank_le_one` and `runRk_sound` that reduces `LeastEps0` to the five tapes; then the ranks of the three in `leaf4` from the wide reader (`leaf4_wide`). Needs: `leastEps0_iff`, `Count.tapes_iff`, `Count.four_rows`. Size: reduction small; the last two tapes unknown. Nearest blocked row: 15 (bounds for calls to the recursive class at ε_f with `8 ≤ wN eC f`); this is a finite list of tapes at ε₀ and uses none of it. Fails if one of the five has rank ε₀ (then `LeastEps0` is false, also an answer), or if the last two do not yield; then the reduction remains.
2. **A second reading of `GeminiCrossRootFourRanked`** (224 lines), needed before item 1 or any page relies on it. Not a blocked row. Small. Fails if a statement says less than its docstring.
3. **The open list brought up to date** (section 3). Small; text only.

`FourExact` is not proposed: for the 12 tapes that now have a rank the search is known to end, but the lists record more than 6000 calls for some and no end for others, and nothing depends on it. Extending `BasesBelow`/`FixedBelow` beyond φ(ω,0) (`GeminiCrossRootFreeBaseVeblen`) is not blocked either; it widens, removes nothing.

## 3. Integration and cleaning

**No page of ours mentions the reports of 23 and 24 December on this area.** The statements marked **OPEN** in `RoadCrossRootMainOpen` now stand as follows; the file is an existing module, so a table in `cross-root/README.md` (row "What is open, as exact statements?") is the better place:

| Statement | Reported by Gemini | Row |
| --- | --- | --- |
| `FourRanked` | proved, `GeminiCrossRootFourRanked.fourRanked` | none |
| `CompareA`, `CompareC` | both refuted, `GeminiCrossRootCompareGap.not_compareA`, `not_compareC` | 17 |
| `BlocksAbove` | proved, `GeminiCrossRootEpsBlocks.blocksAbove` | 13 |
| `RestDecided` | not stated there: `GeminiCrossRootRestDecide3.decRestK` is a `DecidablePred`; `RestDecided` asks for `Computable`. The follow-up claim 0233 is abandoned | 14 |
| `ThirdJoint` | reduced to one case, open (`thirdJoint_of_back`) | 15 |
| `MainQuestion`, `NamesC`, `NamesA` | open; each equivalent to a partial recursive comparison on its class (`GeminiCrossRootNamesBridge`); `NamesC` follows from computable product and power on names (`namesC_of_mul_pow`) | none |
| `BasesBelow`, `FixedBelow`, `SuccAll` (`WqoOpen`) | cases below φ(ω,0), `GeminiCrossRootFreeBaseVeblen` | none |

The equivalence in `NamesBridge` is the only report that touches the central statement. It turns the "or" in the last column of the ROADMAP row ("the map …, or a reduction showing that the comparison is not computable") into two sides of one question. The refutations of `CompareA`/`CompareC` concern the two given programs, not every program; so they do not refute `NamesA`/`NamesC`.

Suggested texts (each old passage occurs once in its file):

- `cross-root/START-HERE.md`, old: "Does the comparison of ranks answer for all pairs of tapes of the two largest classes, `OrdC` and `OrdA`?" New: "Is there a comparison of ranks that answers for all pairs of tapes of the two largest classes, `OrdC` and `OrdA`? The one used here does not (Gemini reports, `not_compareC`, `not_compareA`)."
- Same file, old: "Has this one a rank, and which?" New: "Gemini reports that this one has rank 0 (`fourRanked`, `out4_rank_zero`)."
- `cross-root/EXPOSITION.md`, section 7, old: "Has the tape with four rows in section 4 a rank, and which?" New: "The tape with four rows in section 4 has rank 0, as Gemini reports [`out4_rank_zero`]." and drop `FourRanked` from the statements of that point.
- Same section, old: "Does the comparison answer for all pairs of tapes of `OrdC` or `OrdA`, and is there a program that names all their tapes?" New: "The comparison does not answer for all pairs of tapes of `OrdC` or of `OrdA` (Gemini reports, `not_compareC`, `not_compareA`). Is there a program that names all their tapes?"
- Same section, old: "Is every epsilon number between C and H the rank of a block in the sense of appendix E?" New: the same as a statement, "Gemini reports: every epsilon number between C and H is the rank of a block in the sense of appendix E (`blocksAbove`)."
- `ROADMAP.md`, CROSS-ROOT row, old: "for row 10 and one part of row 9 another model reports a proof, not checked by us" New: "for rows 7, 10, 13, 14, 16, 17, 18 and parts of 9 and 15 another model reports results, filed, not checked by us".
- `cross-root/STATE.md` says of the results on uninscribed steps and on two cuts "not filed and not checked"; both are filed now (`GeminiCrossRootUninscribedSteps`, `GeminiCrossRootTwoCuts`). The same page still calls it open whether the comparison halts on all pairs of `OrdC` or `OrdA`.
- `BLOCKED-OPUS56.md`, last column, status only: 7 "Gemini reports DONE (23 Dec 1505)"; 13 "Gemini reports DONE (1455); a computable version abandoned"; 14 "Gemini reports DONE (1958)"; 15 "Gemini reports DONE (24 Dec 0310)"; 16 "Gemini reports DONE (1448)"; 17 "refuted, Gemini reports (24 Dec 0314)"; 18 "Gemini reports DONE (1506)"; 19 "three claims, all abandoned". The rows stay.

Duplicates: `GeminiCrossRootCompareGap` and `GeminiCrossRootCompareGap2` prove the same refutations in two namespaces and differ mainly in private lemmas; pages should cite one. Unfiled or uncommitted Lean files on CROSS-ROOT: none. (`JointPinsClosureNativeSweep.lean`, uncommitted, is agy's and belongs to E.)

## 4. Not free, and why

- Total translation for the Mixed residual (row 1); `LiftOrd` (row 19); full `ThirdJoint`, `ThirdAll` (next to row 15): blocked for us.
- `RestDecided` in the sense of `Computable` (row 14), a computable table of blocks for all epsilon numbers (row 13): blocked for us. The second would give `NamesC` (`namesC_of_full_table`).
- Computable product and power on all names (`HasNameMulPow`): no blocked row by name, but our programs for it (`BasesPower`, `BasesTimes`) are total exactly when they get the table of row 13; no other way is known. Treat as blocked.
- `NamesA`: needs that and names for the wide blocks; no first step known apart from it.
- `AllRanked` without a measure, and the ranks of the two roots with five rows: open; the new lemma does not cover them (`headF` has a row of length 5 and rank 4).
- Useful running times: free, but nothing needs them.
- No claim of another agent on CROSS-ROOT is active.
