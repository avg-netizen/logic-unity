# CROSS-ROOT: a canonical form without a budget, and when `canonG` stays in the class

Modules `RoadCrossRootUniqTotal`, `UniqFlat`, `UniqPat`, `UniqLit`, `UniqStay` (sources in `scratch/`), after
`../canonical-in-class/` (`canonW`, `tapeW`, `Att`) and `../leaf-budget/` (`descT`). Everything is [Lean] unless marked. No budget, no support
hypothesis. Notation: `TreeIn P`: `P` is the stem followed by the rows of a tree with a description; `TreeBase U`: the same for the rows.

## 1. The total canonical form (`UniqTotal`)
`canonF : Pat → Option Pat` reads with `descT` and writes with `tapeW`.
- `canonF_class (P) : (canonF P).isSome = true ↔ TreeIn P`.
- `canonF_sound`: if `canonF P = some Q`, then `TreeIn Q`, `Valid Q`, and `P`, `Q` have a common rank; `canonF_rank`: the same ranks.
- `canonF_iff`: if `canonF P = some Q`, `canonF P' = some Q'`, `P` has rank `x` and `P'` rank `y`, then `x = y ↔ Q = Q'`.
- `canonF_idem`: `canonF P = some Q → canonF Q = some Q`.
- `canonF_canonW`: it is the value of `canonW n P` for all large `n`.

## 2. The criterion (`UniqStay`); the [conj] of the previous note is true
`tapeD_in (ok : D.Ok) : TreeBase (tapeD D) ↔ Att D ∧ Fr D`. `Att` is the condition for having a tree at all (`attained_iff`).
`Fr (.low f)` is true; `Fr (.idx c)`: for every move with an empty sum inside `c`, at any depth, all digits inside its two positions have finite
exponents (`frS c = true`, a computed test). For tapes: `canonG_in`: if `canonG n P = some Q` and `TreeIn P`, there is `D` with
`descT (P.drop 3) = some D`, `Q = stem ++ tapeD D` and (`TreeIn Q ↔ Fr D`).

Proof. (⇐) `treeP`, the tree of `UniqTree` with the cuts `cutOf`; below a move with an empty sum the two writers agree (`lo_blk`, `cut_fin`).
(⇒) By `Tr.her` it is enough that every literal tape inside `tapeD D` has finite exponents only (`tapeD_lc`, for every `D`, no hypothesis):
- `UniqPat`, `tapeD_pt`: in the rows of `tapeD D`, a pointer to a pointer row `(c, a)` occurs only if a stub over `c, a` follows that row, and a
  pointer to the head of a letter comes before the next head over the same place.
- `UniqLit`, `word_flat`: a literal tape inside such rows has words in which every link goes to the last letter.
- `UniqFlat`, `flat_lo`: the sum of such a word has finite exponents.
This replaces the finite check of `outer_scan` by a proof for all descriptions.

## 3. Least length: no (`UniqTotal`)
`seed_short`: a tape of the class with 8 rows whose canonical tape `canonF` has 13 rows (same rank). In general `tapeW_long`: for `GoodE w` and
`Held w`, `blkW w` is in the class, reads `pureD w`, and `tapeW (pureD w)` has exactly 5 rows more.

## Not covered
- No useful running time: `descT` is slow on negative answers and on tapes that the fast reader does not read (see the leaf-budget note).
- Which tape of the class is a shortest one of its rank, and whether removing these 5 rows is enough. Nothing is claimed.
- `canonG_in` is about tapes of the class; `tapeD_in` needs `D.Ok`.

## Checks
Official build of the five modules: 6276 jobs, `Build completed successfully`, EXIT 0 (`scratch/build-summary.log`). Audit (`scratch/Audit.lean`):
17 theorems, all with exactly propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`, no new axiom, no new kernel computation. No
existing module changed.
