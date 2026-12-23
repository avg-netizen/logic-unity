# CROSS-ROOT: a decidable covering relation on the tapes of the recursive class (23 December 2026)

Modules `RoadCrossRootWqo{Tape,Force,Pick,TapeEx}` (additive; the five modules of `class-wqo` are unchanged).
They use `descT` (`LeafRun`: the description of a tape, computed without a budget) and `treeW` (`UniqTree`: the
canonical tree of a description). Everything below is [Lean] unless marked. **CROSS-ROOT itself stays open.**

## 1. `cov`: no choice of trees (`WqoTape`)
`cov U V : Bool := (treeW D).le (treeW E)` for `descT U = some D`, `descT V = some E`; otherwise `false`.
- `cov_trees`: if `s.desc = some D` and `t.desc = some E`, then `cov s.rows t.rows = (treeW D).le (treeW E)`. So the value is
  the same for **all** described trees of the two tapes. No hypothesis, no budget.
- `cov_class`, `cov_refl_iff`: `cov U V` implies that both tapes are in `TreeBase`; `cov U U = true ↔ TreeBase U`.
- `cov_trans`; `cov_wqo`: every sequence in `TreeBase` has `i < j` with `cov (f i) (f j) = true` (from `Tr.le_wqo`, not from ranks).
- `cov_rank`: if `cov U V`, and `stem ++ U`, `stem ++ V` have ranks `x`, `y`, then `x ≤ y`.
- `cov_equiv`: on the class, `cov U V ∧ cov V U ↔ x = y`. So `cov` is a partial order on the *ranks* of the class: tapes of
  equal rank are not separated.
- `covT U V := cov U V && rowsLe U V`, where `rowsLe` is the embedding of the lists of rows (a row in a row with entries `≤`):
  `covT_refl_iff`, `covT_trans`, `covT_wqo`, `covT_rank`, `covT_antisymm`: a decidable well-partial-order on the *tapes* of
  the class, independent of trees too.

## 2. `own`: the embedding of a chosen tree (`WqoPick`)
`pickTr U : Option Tr`: the answer of `guessT 60` if it is right, otherwise the first tree in the enumeration `treesN`.
`pickTr_spec`: rows `U` and a description; `pickTr_iff`: it answers exactly on `TreeBase`. `own U V` is `Tr.le` of the two chosen
trees: `own_refl_iff`, `own_trans`, `own_wqo`, `own_rank`, `own_tapes` (`own U V → TapeLe U V`). It sees more of the tape than
`cov`, but depends on the choice of the reader. `le_marks`: `row`/`big` and the marked step of a row make no difference for `Tr.le`.

## 3. How far trees of one tape differ under `Tr.le` (`WqoTapeEx`, kernel checked)
Same rows, both described, neither embeds in the other: `split_cat` (bracketing `(ab)c`, `a(bc)`), `split_row` (an open row over an open
row, or one row with the longer word), `split_leaf` (a literal leaf, or a row), `split_cap` (one closing as `cap`, or as `ovr`
with the letter of exponent 1).

## 4. The limit (`WqoForce`)
- `Tr.grow`: if `s.desc = some D`, `E.Ok`, `Att E`, `Pos E.sum`, `D.rank ≤ E.rank`, there is `t` with `t.desc = some E` and `s.le t = true`.
- `only_ranks`: let `R` on tapes be transitive, contain the embedding of described trees, and hold between tapes of the
  class of equal rank. Then `R U V` for all `U`, `V` of the class with ranks `x ≤ y`, if the description `E` of `V` has `Pos E.sum`.
  `sum_pos`: this holds for every `.idx` description and for `.low f` with `f` a limit; the case `.low f` with `f` zero or a
  successor is not covered.
- So a relation such as `cov`, which does not separate tapes of equal rank, cannot also contain `Tr.le` unless it is the order of
  the ranks there. `cov` is not that order (`cov_not_ranks`: `letT`, `nestT`), hence it leaves out some embeddings
  (`cov_not_trees`: `letT.le bigT`, but not `cov`); it has others (`trees_not_cov`: `mixT`, `rowOne`).

## Not covered
- The normal form named in the task (flatten `cat`, join open rows, compare closings by body and exponent) was not built. The
  invariance comes from the description instead. Missing for a form that keeps the words of the tape: a proof that
  the described trees of one tape have one normal form. The four differences of section 3 are the ones found; no proof that these are all.
- Whether the transitive closure of `TapeLe` (invariant under trees, finer than ranks by definition) is decidable, or is already the
  order of the ranks: open. `only_ranks` does not settle it, since it assumes that tapes of equal rank are related.
- Running time: `cov` uses `descT` (exact search if the fast reader fails). `pickTr` uses a blind enumeration if the fast
  reader fails: decided in principle only. [computation], interpreter: a file with
  four runs of `guessT` (`mixT`, `letT`, `lowT`, `rowThree`), two of `own` and one of `cov` on `mixT`, `letT` took 33 s in all;
  `guessT` on the rows of `bigT` was stopped after 60 s without an answer.

Checks: see `scratch/build-summary.log`. Audit (`scratch/WqoTapeAxioms.lean`): 65 of 65 with at most `propext`, `Classical.choice`, `Quot.sound`.
