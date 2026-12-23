# Which constructors of words are needed (23 December 2026)

Continues `plain-everywhere/NOTE.md`. Modules `RoadCrossRootPure{Red,Tape,Min,Iff,Fam,All}` (additive; the earlier `Pure` modules are unchanged).
The eleven constructors of `Wd`: one, put, sm, cat, cap, inn, ptr, ovr, nst, hi, mk.
`Tr.Built S`: all words of the tree, at every depth, use only constructors in `S`.
`Enough S`: every described tree has a described tree with the same rows that is `Built S`.

## 1. Is `hi` redundant without `nst`? No [Lean]
`hi_not_redundant` (PureMin): the tree `holeH` has the rows of `holeT` (`holeH_rows`), is described, uses only `one`, `cat`, `hi` at every depth,
and has no pure tree with the same rows. `hi` with number zero over three pieces has the rows and the amount of `nst`.

## 2. The minimal sets [Lean]
- `enough_iff` (PureMin): `Enough S` if and only if `S` contains `put`, `cat`, `cap`, `ovr`, `hi`, `mk` and at least one of `one`, `sm`.
  So there are exactly two minimal sets, with seven constructors each; `inn`, `ptr`, `nst` are never needed.
- Sufficient, `red_tree` (PureRed): same rows and same description, at every depth, for every described tree, without conditions.
  `ptr` is a marked cut, `nst` is `hi` with number zero, `inn` is `ovr` with the letter `[3 4, 4 5]`, `sm` is `ovr` over `one`,
  `one` is `sm` with the empty letter. `red_inc`: the amount over every good base stays the same.
- Necessary, each by one described tree, for the last word alone: `mkT` (`cat`, `cap`, `mk`, and one of `one`, `sm`), `ovT` (`ovr`),
  `puT` (`put`), `hi1T` (`hi`). `nst_hi`: all constructors but `nst` are enough, all but `hi` are not.
- `hi` is a family with a number `N`. `hi_each` (PureAll): for every `N`, every described tree with the rows of `famT N` has in its last word
  a `hi` with number `N`, where `nst` counts as number zero. `hi_numbers`: a set `Q` of numbers that is enough for the last words
  contains every number. So no bounded form of `hi` is enough.

## 3. Trees with a pure form (no `ptr`, `nst`, `hi`) [Lean]
- `pure_iff_fit` (PureIff): a described pure tree with the rows of `t` exists if and only if a described `Fit` tree with the rows of `t` exists.
  So `Fit` is necessary up to the choice of the tree. The new half is short: a pure tree is itself `Fit` (`Tr.fit_of_pure`);
  the other half is `redundant_fit` of the earlier modules.
- `fit_not_necessary`: it is not necessary for the tree itself. `longT` is described, not `Fit`, and has a pure form: with the first
  closed piece moved into the base (`cutT`, same rows) the base is above the part `par1`, and the tree is `Fit`.
- Where the two part: `Fit` compares the parts with the base at the place where the tree cuts the row, and the same rows can be cut
  at several places. `pure_iff_fit` still quantifies over trees; it is not a condition that can be read off one tree.

## Not covered
- A condition on `t` alone, or on its rows alone, equivalent to having a pure form. [conj] A larger base only helps (`inc_mono`),
  so the cut with the longest described base should decide; this needs that two cuts of one row list are compatible, which is not proved here.
- Minimality is about constructors of words. Constructors of trees (`leaf`, `src`, `stub`, `row`, `big`) and of steps were not varied,
  nor the parameters of `mk` (path, number of rows) and `ovr` (letter).
- In 2 the counterexamples are open rows over the seed. Nothing is claimed about closed rows.

## Build and audit
Official build of the six modules: `Build completed successfully (6283 jobs)`, EXIT 0. Axiom audit 22/22 (`scratch/PureAxioms2.lean`):
only propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`.
