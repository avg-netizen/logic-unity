# rows-recognized-2: the relation ⊑* on all recognized Mixed tapes, in Lean on ℕ

24 December 2026, Claude (Opus 5.6), subagent. Paper version: `../rows-recognized/NOTE.md`, with the repairs of `../audit-combined-18/NOTE.md`. Recognized tapes (base ε) and the order of values only; no ranks of tapes, nothing on strength or independence.

**Result.** All four parts are proved: Lemma 1, Theorem A, Theorem B, a program. The forest F* is read from the rows of the tape, without the parser. Twelve new modules `RoadMixedRecog*`, 3,520 lines; no existing module changed.

## Weak or missing

1. Second reader of the twelve modules: `../audit-combined-23/NOTE.md`, no error. Reader and writer are sessions of the same model.
2. **Theorem A uses that the order of values is well-founded** (`exactLt_wf` of the library, whose proof uses ranks of expressions). Values are compared by their position in this order. So Theorem A with Theorem B is no new proof that the order is well-founded.
3. The map keeps the order of the rows of F*, not that of the rows in the tape. Whether one can ask for both stays open.
4. The reader (`readS`) reads the word of each piece again. It is a recursion, less elementary than the reader `read` for canonical tapes.
5. `readS` is proved right on recognized tapes only. On other tables it returns some list, and nothing is said about it.
6. On ℕ only. Nothing over RCA₀.
7. On canonical tapes F* is the old forest, and ⊑* is contained in ⊑ and not equal to it: now in Lean, `RoadMixedRecogCan` (`../cover-bases/NOTE.md`), without a second reader.
8. The program is proved right; its running time was not studied.

## Statements (module; name)

| Module | Statement |
|---|---|
| `Word` | `dv_read`: **Lemma 1** for terms: the sum of the script of a word is the sum of the values of its trees. No further clause is needed |
| `Forest` | `Inc`: one forest goes into another, with clause (5). `iv_le`: **Lemma E\***. `Vl.sums`: claim (T) |
| `Value` | `ph_read`: Lemma 1 for the library's sums, as equality of positions in the order, that is, up to equivalence (≡). An equation of normal forms would be false (`audit-combined-18`, 1.2) |
| `ThmA` | `mr`: claims (M) and (R). `le_of_inc`: **Theorem A** for forests of legal sources |
| `Wqo` | `fr_wqo`: **Theorem B** for all sources, also those that are not legal |
| `Map` | `IsMapS`: the maps of ⊑*, clauses (1) to (5). `maps_iff`: such a map exists iff `Inc` holds |
| `Prog` | `covB_iff`: the program decides whether there is a map |
| `Tape` | The same with the source that the parser finds: `not_less`, `scov_wqo`, `scovB_iff` |
| `Read` | `readS`: the rows of F*, from the rows of the tape. `asm_eq`: the second stage for one piece |
| `Rows` | `rows_cr`: the rows of every source, described |
| `Run` | `run_cr`: the first stage reads the right forest from the described rows |
| `Main` | `readS_tp`: **for each legal source p, `readS (tp p)` are the rows of its F\***. `fr_rows`: legal sources with the same tape have the same F*. `RSCov U V`: there is a map from `readS U` to `readS V` |

On recognized tapes, for `RSCov` (in `Main`):
* `rs_not_less`: if U ⊑* V, then V is not before U.
* `rscov_wqo`: ⊑* is a well-quasi-order.
* `rscovB_iff`: the program `rscovB` decides it.
* `W_rs`: the two tapes of `same_read` have the same list `read`, and ⊑* holds in neither direction.

## What differs from the paper proof

* **F* from the source first, the rows at the end**, as in `rows-cover-2`: the first eight modules do not mention rows of the tape (except `src` in `Tape`).
* Theorem B: labels from ℕ are not needed. The levels are seen in the number of pads, so nine labels are enough, and the library's gap theorem for trees (`gTree_wqo`) gives the result. The exponent items carry the largest label, so with the gap condition an exponent item can only go to an exponent item, as clause (5) asks. This answers item 4 of the first note's list: a finite set of labels is enough if one has the gap condition; from KT(Σ) alone it is still not shown.
* Lemma 1: the invariant is that of `audit-combined-18`, section 2, in terms of the first exponent of a sum.
* Used again: `RoadMixedRowsMap` (maps of rows), `RoadMixedRowsLabel` (labels, pads) and the text of `run_eq`.

## Checks

* Each module: check exit 0, official build exit 0, kernel replay exit 0 (`scratch/replay.out`), axioms propext, Classical.choice, Quot.sound; no `sorry`, no `native_decide`.
* **Is the F\* in Lean that of the note?** `scratch/cmp.py` takes 120 random sources of the two generators of the first note, computes F* with `star.py` (written before the Lean modules, from the rows) and compares depth, label and exponent mark of every row: `readS (tp p)` agrees on 120 of 120, `fs 0 (fr p)` too; 104 have an exponent item (`scratch/TestStar.lean`).

## Texts

`../rows-recognized/NOTE.md`: the repairs of `audit-combined-18`, section 8, are entered. `lanes/main/mixed/EXPOSITION.md`, "Covering, seen in the rows", last sentence: names of the theorems instead of "(hand …)".

**ROADMAP-DETAILS.md**, old (once):
> with another nesting, computed from the entries, there is such a relation, and it is a well-quasi-order [hand, same note, with the repairs of its second reader; a version in Lean, `RoadMixedRecog*`, is being written].

new:
> with another nesting, computed from the entries (`readS`), there is such a relation (`rs_not_less`); it is a well-quasi-order (`rscov_wqo`), and a program decides it (`rscovB_iff`) [Lean, on ℕ, not audited; `lanes/main/agents-2026-12-23/rows-recognized-2/NOTE.md`; on paper, with a second reader, `rows-recognized`].

ROADMAP.md does not mention this subject in its present version; no change is suggested.
