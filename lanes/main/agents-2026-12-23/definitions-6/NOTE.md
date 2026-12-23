# Corrections to the plain statements after audits 19 and 21, and to the exposition after its first reader

23 December 2026, Claude (Opus 5.6). No new theorem on ranks.

## Statements changed [Lean]

- `PlainArith.SeqOne`, part of `ArithResults`: now `∀ x < H, ∀ n, (∃! y, Entry x n y) ∧ ∀ y, Entry x n y → 0 < x → y < x`. Before, the bound stood inside "exactly one" and did not exclude a second entry that is not below x.
- `PlainCount.NatSumKnown`, part of `CountResults`: now `(∃! z, NatSum x y z) ∧ ∀ z, NatSum x y z → z < H` for x, y < H. Before, a second natural sum of size H or more was not excluded.
- Both new forms imply the old ones (`old_seq`, `old_nat` in `scratch/Audit.lean`). `PlainRoot.SeqOneStrict` is now word for word `SeqOne` (`same_words`); the name is kept, since notes refer to it.
- Older scratch files that take the old forms apart no longer compile as they are, for example `audit-21/scratch/NatStrict.lean`. They were not changed.

## The search for the same fault

All `∃!` in the files `RoadCrossRootPlain*.lean`; there are 10, one of them in `SeqOneStrict`. Phrases like "exactly one" without `∃!` were searched, too.

| Statement | Inside "exactly one" | Comment | Without the side condition |
|---|---|---|---|
| `PlainArith.SeqOne`, `PlainCount.NatSumKnown` | a bound | said more | true; now stated |
| `PlainArith.HardyKnown`, `PlainRun.FastKnown`, `PlainCount.PartsKnown` | nothing | right | – |
| `PlainMore.LeastRows` (not changed) | "proper beginning" | right, names it | false: two valid tapes of rank ω [Lean, `least_needs`] |
| `PlainMore.CanonKnown` (not changed) | `Index` | right ("sum c as above") | false: ω^0 + ω^1 = ω^1, two sums with one value [Lean, `sum_needs`] |
| `PlainMore.CoveringKnown` (not changed) | `Normal` | right ("normal term") | false: 1 + ω = ω, two terms with one value [Lean, `term_needs`] |
| `PlainRoot.OneAddress` | accepted by the program | right ("of them") | false: from the tape of rank ω the addresses [0] and [1,0,0] lead to the same tape under rule 3 [computation, `#eval`] |

In the last four the condition says which objects are counted; it is not a bound on the result. The statements "at most one" in `Coverage`, `RunEnds`, `JointCanon`, `NamesCanonical` have no side condition of this kind.

## Comments changed

`LongestTower` ("of a tape reached from the chain"), `JointArith` (x^y with x < ε_(ω^ω) ≤ y is not covered), `JointPieces` (membership in the class is not part of the statement), `FiveRows` (the remark on six other tapes is not part of it), the heads of `PlainArith`, `PlainRoot`, `PlainRootProof`.
From `recheck/scratch/corrections.py` the two entries for `PlainArith` are taken out: one is applied, one is no longer needed. `check`: 81 changes in 47 modules, 0 objections. `apply` was not run. The printed table `corrections.md` still has the two rows.

## Exposition

- Appendix F, one root: the case that only the second address is used up at equal numbers of rows (`goesOn`).
- From the first reader's list: places from the end; rule 5 completes all rows of the resulting tape, also the old ones; "stable" without the unnecessary words, and what Lean asks instead (appendix A); "at least l+5 entries"; "B followed by D, which has n rows"; where block, jump, C and F_n are defined (section 4);
  the pairs for which the comparison is proved in `OrdC`; where 2604 = 3·4·217 comes from (appendix F); what a normal measure is (section 7).
- Rule 5 was checked against `Plain.completeAll`, which goes through all rows. The old wording gives another tape for `(0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,3,4,5)(4,5,6)` [computation, `scratch/Audit.lean`].
- The main text before the appendices has 5844 words (5668 before).

Not done, since the file is not one of those named for this target: the reader's remark on the comment of `PlainMain.CompareKnown` ("with a function f" can be read as "for every f"; the statement says "for some f").

## Checks

Official build of the proofs of all eight statement files: EXIT 0, 6655 jobs, 17 modules built anew (`scratch/build-summary.log`). `definitions-5/scratch/Check.lean` run again: EXIT 0, the same numbers of definitions (31, 124, 158, 151, 64, 50, 51, 105, 94), none outside `Plain`, only propext, Classical.choice, Quot.sound (`scratch/CheckAgain.log`).
