# CROSS-ROOT: the canonical tape and the class

Modules `RoadCrossRootUniqCut`, `UniqMixed`, `UniqTree`, `UniqImage`, `UniqRead`, `UniqOut` (sources in `scratch/`, import chain in this order
after `WriteTape`). Everything below is [Lean] unless marked. Notation: `Tr` trees, `Tr.desc` the description of a tree, `TreeBase U` the rows
`U` of a tree with a description, `TreeIn P` a tape `P` = stem ++ such rows, `C` the root.

## Answer
1. **`canonG` can leave the class.** `canonG_outside : ∃ P Q N, TreeIn P ∧ (∀ n, N ≤ n → canonG n P = some Q) ∧ ¬ TreeIn Q`. The example has
   the description `pureD outerE`, `outerE = .move 0 .seed (.move 0 .seed .seed [(some .seed, ω)]) []`; `outer_out : ¬ TreeBase (tapeD (pureD outerE))`
   (65 rows, no bound on the tree).
2. **Exact set of attained descriptions.** `attained_iff (D) : (∃ s : Tr, s.desc = some D) ↔ D.Ok ∧ Att D`.
   `Att (.low f)`: `f.repr < ω^ω` or `f.repr` is a limit (`Order.IsSuccLimit`, so not 0). `Att (.idx c)`: `HeldS c`, that is, every move with an
   EMPTY sum inside an expression of `c` is `Printable 0` (`PointerCoverNormalShape`: every digit in it has a letter, and the index of a move is
   at most the indices of the moves inside it). By rank:
   `class_ranks : (∃ P, TreeIn P ∧ HasRankRaw P x) ↔ ∃ D, D.Ok ∧ Att D ∧ D.rank = x`.
3. **`Tr.desc` is not onto `Desc.Ok`.** `succ_out`: no tree has `.low (ω^ω+1)` (`Ok` is trivial for `low`). `empty_out`: `pureD emptyE` with
   `emptyE = .move 0 (.move 0 .seed .seed [(none, 1)]) .seed []` is `Ok` and no tree has it.
4. **A canonical form inside the class.** `treeW D : Tr` and `tapeW D` are computable functions of the description.
   `canonT (s) (h : s.desc = some D) : (treeW D).desc = some D ∧ (treeW D).rows = tapeW D ∧ TreeBase (tapeW D)`. No other hypothesis.
   On tapes, `canonW n P` (`n` is the budget of the reader `treeG`):
   - `canonW_sound`: if `canonW n P = some Q` then `TreeIn Q`, `Valid Q`, and `P`, `Q` have a common rank.
   - `canonW_settles`: for `TreeIn P` there are `Q`, `N` with `TreeIn Q` and `canonW n P = some Q` for all `n ≥ N`.
   - `canonW_iff`: for two tapes with values `Q`, `Q'` (any budgets), equal rank ↔ `Q = Q'`.
   - `canonW_idem`: `canonW n P = some Q` and `canonW m Q = some Q'` give `Q' = Q`.

## Why
- Rows and steps of a tree add only nonempty sums. A move with an empty sum comes only from a literal leaf (or `src`). `canonG` writes the cut
  `ω^f` for `f ≥ ω` with `stub` rows, which literal leaves do not contain. `cutW f` uses pointer rows only (`cutW_word`), so
  `blkW_mixed : Printable i w → ∃ p : Mixed, p.legal ∧ p.rows (lifted epsStep i) = blkW w` and `leafG` reads it (`leafG_blkW`).
- Refutation: `Tr.her`: a property of expressions that passes to parts and to moves with nonempty sums (`Her`) holds in the description of a
  tree if it holds for all literal tapes that stand inside its rows (`Emb`: up to the renaming of a placed block). The property `frB`: inside the two
  positions of a move with an empty sum all digits have finite exponents. The 65 rows are checked completely (`outer_scan`, kernel `decide`).
- `UniqRead`: `rd_eq`: the reader `descend` of literal tapes with two guards is the same function; `descF_eq` for `describe`. The kernel reads
  60 rows in about 9 s instead of 23 to 50 s [computation].

## Not covered
- Which tapes of the class keep their `canonG` tape in the class: only the one counterexample is proved. [conj]: it stays inside exactly when no move with
  an empty sum contains a digit with exponent ≥ ω (Lean shows only that the example has one and that its rows contain no such leaf).
- No computable bound for the budget `N` in `canonW_settles` (it depends on the leaf budget).
- `tapeW` is not claimed to be the shortest or least tape of its rank, and nothing is said about ranks outside `class_ranks`
  (in particular whether other tapes, not in the class, reach them).
- `canonW` is only for tapes in the class; it is the reader `treeG` followed by a writer.

## Checks
Official build of the six modules: 6265 jobs, `Build completed successfully`, EXIT 0, peak 3.85 GB (`scratch/build-summary.log`); `UniqOut` takes
about 2 minutes (finite check, one kernel computation at a time). Audit (`scratch/Audit.lean`): 21 theorems, all with exactly propext,
Classical.choice, Quot.sound. No `sorry`, no `native_decide`, no new axiom. No existing module changed.
