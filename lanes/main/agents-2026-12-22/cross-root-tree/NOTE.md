# CROSS-ROOT: one recursive class, and every closing over any word of described steps

22 December 2026, Claude (Opus 5.6). Claim `2026-12-22-2102-claude-opus56-recursive-mixed-class`.
Modules `RoadCrossRootTree{Move,Syn,Read,Fast,All,Ord,Joint,Ex}`. **CROSS-ROOT itself stays open.**

## 1. The class [Lean]

`Tr`, `Sp`, `Wd` (`TreeSyn`) are one mutual syntax for rows, steps and words. A row over a mixed
word may itself be a base, a position, a coefficient or a letter, to any depth. The ε-step may
occur in a word together with inscribed steps. The earlier class is included (`GenBase.tree`).

- `Tr.reads`: the computed description has the rank of the rows.
- `treeD_iff`: at each leaf budget `n`, the reader `treeD n` returns `D` on `U` exactly when `U` is
  the row list of a tree with budget `n` and description `D`.
- `treeF`, `treeG`: a faster reader whose answers are checked; `TreeBase.found` says that every row
  list in the class is read once the budget is large enough.
- `cmpZ_sound`, `cmpZ_total`: exact comparison of two such tapes through descriptions, with no
  names built.
- `nameZ_sound`, `nameZ_total`, `translator_restZ`: the class is a clause of the joint translator.

## 2. Parts and letters larger than the base [Lean]

Earlier theorems needed parts and letters at most the base. `TreeMove` removes this.

`Moves S f`: over a block of ε rank `r` the segment `S` gives a block of rank `f r`, with `f`
monotone and `r ≤ f r`. Steps with letters, words and closings of moving segments all move.
`Moves.row`: if `r ≤ r' ≤ f r`, a closing or smallest interior row has the same rank over `r` as
over `r'`. One pass of a word goes above each of its parts and letters (`Wd.moves`), so the rank
may be computed over the largest of them.

`every_row` (`TreeAll`): **every closing and smallest interior row over any word of described steps,
over a described base, is in the class.** "Described step" (`Wd.FineW`) means: position and
coefficient have expression values fine at the stage of the step, and a letter has an expression
value fine at that stage or is a small letter that the reader reads. No size is asked for.

## 3. Examples and timings

Kernel checked (`TreeEx`): `mixT`, `letT`, `nestT`, `bigT` are described; mixT < letT < nestT
(`order`). `bigT` has a coefficient and a letter above its base, the seed; over the seed itself its
word has no sum (`bigT_not_small`), so the row form with a larger part is needed for this tree.

[computation] Rows 46, 54, 126, 170 for mixT, letT, nestT, bigT. Naming with `treeC` at budget 60:
mixT 0.3 s, letT 4.1 s. The fast reader took 22.8 s on nestT before `Tr` had its second row form;
it was not timed again after. On bigT the fast reader did not finish in 200 s, so for bigT there is
only the kernel check of its description, not a run of the reader.

## 4. What is not proved

- No bound on the leaf budget, hence none on the running time of the readers or of `cmpZ`.
- The rows covered are closings and smallest interior rows (`o ≠ .opn` in `every_row`). Other
  interior pointers are not covered.
- Parts or letters whose rank is not an expression value are not covered.
- It is not proved that a mixed row lies outside the earlier class.

Lake build of all eight modules: exit 0, 6240 jobs. Axiom audit of 30 theorems: only `propext`,
`Classical.choice`, `Quot.sound`.
