# Canonical names without stability; all roots with at most five rows; the comparison at `limR`

Three new modules `RoadCrossRootBases{Tame,TameFive,TameCount}` (namespace `…Calc.Gen.Unst`); no existing module was changed. Continues `../unstable-roots/NOTE.md` (words and `limR` there). One common root throughout.

**Result.**
1. The canonical names of A-R2022 and their order isomorphism hold for every valid ranked root that passes the test `tameB`, with the same programs. The test is primitive recursive.
2. Of the eight five-row roots that fail the test, six have no names at all. The other two cannot satisfy the comparison: if one of them has a rank, it is a counterexample with five rows. Without a hypothesis it is not decided whether they have a rank, so **"six rows is least" is not proved**; it holds exactly if neither has one. If there is a normal measure, or a nontrivial rank-into-rank embedding, every valid tape has a rank, and then **five is least** (`least_five_measure`, `least_five_rank` in `WqoFive`, `WqoFiveRank`; added by audit-15).
3. At `limR` the number of the rows of two forms decides instead of the number of all rows.

## 1. Canonical names [Lean], `BasesTame`

- `Fit P`: `P` is ranked and the scan orders its names as their ranks. From this alone follow all statements of A-R2022 on `good` and `canon`: `Fit.exact` (one accepted name for each ordinal below the rank), `Fit.iso`, `Fit.well`, `Fit.exact_type`, `Fit.exact_pos`. The proofs are those of A-R2022; stability entered them only through the comparison.
- `Tried P`: valid, ranked, `tameB P.length P = true`. **`Tried.iso`**, `Tried.exact`, `Tried.exact_type`, `Tried.exact_pos`. `Tried.child`: calls keep the condition.
- The stable case is an instance: `Tried.stable`, and the values are the same (`Tried.val_stable`).
- **`tameP_pr`**: a form of the test for all tapes is primitive recursive; `tameP_eq`: on valid tapes it is `tameB`. `canonical_uniform` puts test, names and scan together.
- `limR_not_fit`: at `limR` the condition fails, so the test cannot be dropped.

## 2. At most five rows [Lean], `BasesTameFive`

- `eight_iff`: among the valid tapes with at most five rows the test fails on exactly eight (kernel check over the lists of `tapes_iff`).
- **`six_free`**: row 3 = `(2,3,4)`, `(0,2,3,4)` or `(1,2,3,4)` with step 1: no successor tape is reached, by any calls, ranked or not. So there is nothing to compare. Proof:
  - a successor tape ends with a row of five entries;
  - `noFive_free`: a valid tape without a row of five entries never gets one. Copying keeps the length of a row, and completing a row of seven or more entries gives only longer rows;
  - `limit_free`: in these roots every row of five entries gets a new entry when it is completed (`AllGrow`, kept by copying). The first call is by rule 4, the second by rule 5, and after that no row of five entries is left (`completed_noFive`).
- `Fit` includes "ranked", so `five_not_fit` alone would also hold for a root without a rank; the content is in `five_wrong`.
- **`five_not_fit`**, `five_wrong`: `rootF 3`, `rootF 4`, that is `(0,1,2,3,4) (0,1,3,4,5) (0,1,2,c,5,6)` with steps 2, 2, 3 after the two base rows, c = 3, 4. If such a root is ranked, then
  - two addresses, one through call 0 and one through call 1, lead to the same successor tape, and the scan says that the first is earlier;
  - an address with a greater rank is also called earlier than one with a smaller rank.
- Why: call 0 gives a tape `A` that is shorter than the common beginning of the two completed forms. As long as the second cursor stands at longer tapes, only that cursor moves, and the scan says "earlier" whatever the first address is (`scan_high`). A stable ranked tape goes down to each of its prefixes without a shorter tape before (`hi_prefix`); this gives the second address. `Clash.wrong` is the general form.
- These addresses exist by `complete_prefix_reached`, which needs the rank. They are not written out, and **no successor tape has been met by a computed walk**: the leftmost walks exceed 20000 rows with M and limit calls only (`trace.py`).
- **`five_iff`**: for a valid ranked root with at most five rows, `Fit` holds if and only if the root is not one of the two. `four_fit`: with four rows always. `least_rows`: a five-row exception exists if and only if one of the two is ranked. `six_exists`: `limR`, six rows, rank ω.

## 3. The root `limR` [Lean], `BasesTameCount`

- `Below`, `limR_below`: every tape below `limR` belongs to one of seven families.
- **`below_rank`**: its rank is the number of its rows of the forms `(0,1,2,n,n+1)/2` and `(n,n+1,n+2)/1`, n ≥ 3 (`marks`). A block of three rows that is not completed and its completed form with four rows both count 2; this is why the number of rows misleads.
- **`limR_compare`**: `countEarlier`, which counts these rows at the two ends, orders all names of `limR` as their ranks. `limR_value`: the name's value is the count less 1.
- This is for `limR` only. `marks_not_rank`: `lowP` has rank 8 and another count.

## Checks

- Official build: `build-summary.log`. Axioms: 99 theorems and 3 noncomputable definitions, at most propext, Classical.choice, Quot.sound.
- `chk.py`: 150 tapes below `limR` (calls 0 to 3), computed rank equal to the count in all; 16128 tapes in random walks from the six roots, no successor tape, and no row of five entries after two calls.

## Not covered

- Whether `rootF 3` and `rootF 4` have a rank without a hypothesis.
- Which roots that fail the test are counterexamples. Not all, also among those with names: `fit_not_tame` in `WqoFit` (audit-15). `Clash.wrong` gives it for roots with the data of `Clash`.
- Canonical names for `limR` with `countEarlier` in place of the scan; a comparison for other roots that fail the test.

Correction, 23 December, audit 16: the rules are now numbered as in the exposition, section 1 (before: 2, 3 for rules 4, 5).
