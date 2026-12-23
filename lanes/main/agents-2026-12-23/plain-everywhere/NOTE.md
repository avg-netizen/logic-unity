# The recursive class without ptr, nst, hi at every depth (23 December 2026)

Question: has every described tree the rows of a described tree in which no word, at any depth, uses `ptr`, `nst` or `hi`?
**Answer: no in general [Lean]; yes for the class `Fit` [Lean]; `ptr` alone is always redundant [Lean].**
Modules `RoadCrossRootPure{Norm,Top,Low,Word,Tree,Rows,Hole,Not,Ex}` (additive; nothing existing was changed).
`Tr.Pure`: no `ptr`, `nst`, `hi` in the base chain, parts, letters and steps, at any depth.

## Proved [Lean]
- `not_redundant` (PureNot): not every described tree `t` has a `t'` with `t'.rows = t.rows`, `t'.desc.isSome` and `t'.Pure`.
  The counterexample is `holeT` (PureHole): an open row over the seed `sd`, 139 rows, last word
  `cat (one eps) (nst topS (one topS) (one lowS1) (one ins1))` with `par1 = row cls sd ins1 (one ins1)`,
  `par2 = row cls par1 ins1 (one ins1)`, `topS = ins 1 par2 sd`, `lowS1 = ins 0 par1 sd`. `holeT_desc` is checked by the kernel.
- `hole_last_word` (stronger): no described tree whose *last word alone* is free of the three constructors has the rows of
  `holeT`; its parts, letters and base may use them. This covers the leaves, `src` and `stub` too.
- `redundant_fit`: if `t.desc.isSome` and `t.Fit`, there is `t'` with `t'.rows = t.rows`, `t'.desc = t.desc`, `t'.Pure`.
  `Fit` asks something only at an *open* `row o U s w`, at every depth: `w` is one closed row, or `w` has no `nst`/`hi`, or every part
  and letter of `w` is at most the description of `U`. Closed and `inn` rows, `big` rows and stubs carry no condition of their own.
  `holeT_not_fit`: `holeT` is outside.
- `redundant_ptr`: if `t.desc.isSome` and `t.Soft` (no `nst`, `hi` at any depth; `ptr` allowed), the same conclusion holds.
- `amount_not_fine` (PureEx): an amount does not imply `Wd.FineW`, even inside a described closed row. Example `coarseT`.
- Tools: `inc_mono` (an amount stays the same over a larger good base), `inc_up` (a word with an amount is absorbed in every larger step),
  `amount_plain` (for a word with an amount whose parts are bounded as in `San (lowA D)`, a plain word with the same rows
  and the same amount), `soft_amount`, `key_tri` (keys are linearly ordered), `word_ref` (a word refers only to slots below 5 or its own).

## The two difficulties named in the task
1. Fineness: not implied by an amount, and not needed. `amount_plain` replaces `FineW` by the bound on the parts.
2. Agreement of descriptions: equal rows give equal descriptions (`Reads.unique`), so expressions and keys are unchanged.

## Why `holeT` is out of reach [Lean: `hole_word`, `part_false`, `hole_op`, `hole_shut`]
`nst` computes one amount for the whole closed word, where the lower parts are absorbed by `topS`. Without `nst` the inner closed word
`lowS1, ins1` needs its own amount over the seed. It has none, since `par1` is above the seed. A larger base is available only through
`big`, and an open `big` asks for a word that is one closed row, which the word of `holeT` is not.

## Not covered
- `Fit` is sufficient. It is not shown to be necessary, nor to be the largest class: some trees outside `Fit` may still have a pure form.
- Whether `hi` alone, without `nst`, is redundant: not examined. The counterexample uses `nst`.
- Whether a wider rule for open `big` rows would make the three constructors redundant [conj: this is the only obstruction].
- The result is about the calculus of trees, not about ranks: `holeT` has its rank and its description.

## Relation to Gemini's result of the same night
`_Inbox/gemini/logic-unity/GeminiCrossRootAllPlain.lean` and its memo 2026-12-22-2346, done independently on the same target.
Checked here on 23 December against the repository's `SamePlain` (single file, import line shortened, not an official build): no errors, no `sorry`,
eight printed theorems with only propext, Classical.choice, Quot.sound. The main statements say what the memo says.
- Same in both: equal rows give equal descriptions. This was in the library already (`Desc.unique`, `Reads.unique` in GenName);
  Gemini's `desc_eq_of_rank_eq` proves it again.
- Gemini `allPlain_of_plainable`: same rows, same description, for `TrPlainable` trees. A row must be closed or shut *with `FineW`*,
  or its word must already be plain. An open row that is not shut and has `ptr` is not covered.
- Here `redundant_fit`: no fineness is asked for, and open rows with `ptr`, or with all parts at most the base, are covered.
- The two classes are not nested by definition: for a row or word covered by `FineW`, `TrPlainable` asks nothing about the row's own step and
  the steps written at closings, which are replaced; `Fit` asks that these steps are `Fit` too. A union of both conditions was not worked out.
- Gemini's two open edges: non-`FineW` absorbed steps are settled positively here (`amount_not_fine` shows that they occur,
  `redundant_fit` does not need fineness); the open non-shut boundary, graded [hand] there, is settled negatively by `not_redundant` [Lean].
  In `holeT` the part above the base is the position of a step; the memo describes the same mechanism with a letter.

## Build and audit
Official build of the nine modules: `Build completed successfully (6277 jobs)`, EXIT 0. Axiom audit 23/23 (`scratch/PureAxioms.lean`):
only propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`.
