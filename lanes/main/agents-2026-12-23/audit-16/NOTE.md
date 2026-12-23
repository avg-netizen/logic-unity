# CROSS-ROOT: audit 16, orders read from the rows, closure, one covering, one common root (23 December 2026)

Claude (Opus 5.6). Commits read: d240a8b, 93a7e92, 486a0d8, 7ea409c, 8942db7, b6d518e. **CROSS-ROOT stays open.**
Method: each statement named in the six notes and their log paragraphs was compared with its Lean text; proofs were not read line by line. Small checks: `scratch/Vac.lean`, no errors.

## Wrong or incomplete
1. **Rule numbers.** The exposition numbers the rules 1 (two rows), 2 (last row away), 3 (successor), 4 (limit), 5 (copy and complete). `tame-exact` said "rules 1 and 3" for 2 and 5; `unstable-roots` said 2 for 5 and "1 and 3" for 2 and 3; `tame-roots` said 2 and 3 for 4 and 5; my own `computable` said 3 for 5. The notes are corrected, with a remark, and the docstring in `RoadCrossRootMainComp`. **Not corrected**, docstrings in modules of other lanes: `BasesExactNew` lines 6, 40, 74; `BasesUnstCone` lines 6, 54, 65, 181; `BasesTameFive` line 92.
2. **Empty cells in the closure table.** No tape of the recursive class falls under rule 2 or 3 (`tree_no_del`, checked in `Vac.lean`; it is inside the proof of `call_low`). So "yes" there says nothing, as in the cell on parts of a sum. The notes said this for the parts only.
3. **`fit_iff`** was called the exact condition without a remark that it still speaks of the scan (`Cross A B`). It is a reduction to pairs of calls of unstable limit tapes, not a test.

## Right, with the points that were asked
- `nest_rank`: only the rank of P has to be below C. `nest_wqo`: below one θ < C. Below C as a whole it is false (`nest_antichain`, `names_antichain`).
- `lift_rank` needs that Q has no row `V`; `noV_needed` shows this. For names below C there is no condition (`least_noV`).
- **`GapLaw`** [Lean, `Vac.lean`]: its hypothesis `Tl` holds for trees with labels M−1 below the top label M, for every M ≥ 3 (`tl_path`); for M > N there is no map from the tree for M to that for N (`no_umap`). So the statement is not empty, and it is not true for each pair. Whether it holds is open here. [hand] `GapThm` looks like a case of the known theorems on trees with gaps; this was not checked against the literature.
- `four_no_answer`, `sound_not_needed`, `least_no_answer` have the hypothesis "ranked"; the note says so.
- The table of `rule-five` agrees with `ans5` in all 56 cells (evaluated); two are open (`decide`).
- `covL_joins`, `covL_low`, `covL_below`, `covL_sharp`, `nest_covL`: as in the note.
- The option `autoImplicit` is on, so a misspelled name in a statement can become a variable. The files of main theorems and the modules with the statements audited here were compiled with the option off. The unknown names it reported are ordinary variables: `x` in `MainJoint`, `k'` in `OpsEdgeMain`, `N` in `BasesExact`, `f` in `BasesExactNew` (at most two messages for each module were read).

## New
`RoadCrossRootMainOrder`: 15 statements over `Main` and `MainComp`, proofs by citation, `autoImplicit` off; official build EXIT 0, axioms `propext`, `Classical.choice`, `Quot.sound`. It is not imported by `Main`, because `MainComp` stands on `MainOpen`, which imports `Main`.
All modules of these lanes can be imported together with `Main`, `MainOpen`, `MainComp`, `WqoOpen` (`scratch/Join.lean`; the unknown names there are only names without their namespace).

EXPOSITION: sections 4, 5, 7 and appendices D, F; edits in `scratch/expo.py`, `trim*.py`. Every name in backquotes was looked up in the library by its last part.

## Not checked
Proofs line by line; the [computation] entries of the notes; the running lanes `stages`, `gap-law`, `first-limit`, `recheck`.
