# CROSS-ROOT: closings over words of different steps; gap terms; which closings are describable

22 December 2026, Claude (Opus 5.6). Claims `2026-12-22-2035-…-gap-term-clause`, `2026-12-22-2035-…-describable-iff`, `2026-12-22-2040-…-mixed-step-words`.
Modules `RoadCrossRootGen{Gap,Iff}`, `RoadCrossRootMix{Law,Syn,Read,Fast,Joint,All,Ex}`. Dot's `DotCrossRootGapTermAll` is filed unchanged from the inbox. **CROSS-ROOT itself stays open.**

## 1. Dot's gap terms in the joint translator [Lean]

`nameU` uses Dot's reader for assembled gap terms next to the clauses of `nameT` (`nameU_sound`, `nameU_total`). Its closure contains the closure of `nameT` (`wideG_U`) and Dot's (`gap_U`).

## 2. Which closings have a described rank [Lean]

`describable_iff`: over a described base of rank ≥ C, take a closing or smallest interior row in the inscribed step of stage i, with **any** blocks as position and coefficient and a word whose sum is fine at stage i. Its rank is the rank of a description if and only if the position and the coefficient have the ranks of expressions fine at stage i.

## 3. Words that mix steps [Lean]

Until now every word used one step. Here the letters of a word may be different inscribed steps.

* **Law.** Relative to a step function G over a base z, the ranks above z fall into windows between consecutive points of G. A word in the step of G moves the window by its sum (`top_pass`). A word in a smaller step stays in its window (`low_pass`), if its function fixes the points of G above z and its sum is below them. A closing over a mixed word has exactly the rank of the closing over the sum in the largest step (`Pass.close`); the smallest interior row likewise, with ω^ω (`Pass.inner`).
* **Order of steps:** stage, then position, then coefficient. Two steps with the same three values count as the same step even when their rows differ (`absorb`, `sameK_eq`).
* **Syntax and ranks.** `MW`, `MRow`: words over any steps, closings nested at any depth. `MRow.reads`: a described row is a block of the computed rank.
* **All mixtures of small steps.** If each step has position, coefficient and letters at most the base and fine at its stage, then every closing and smallest interior row over every such word has a description (`small_word`, `small_row`, `small_in`). The steps need not be compared in advance.
* **Reader and names.** `mixD_iff`: exact at each leaf budget. `mixC_sound`, `mixC_settles`; the joint translator with this clause is `nameM` (`nameM_sound`, `nameM_total`, `translator_restM`).
* **Examples checked by the kernel.** `mixE`: stage 0, stage 1, stage 0 again, closed over the seed; its rank equals that of the closing with the stage-0 steps removed (`mixE_same`, `mixE_target`). `mixN`: a closing over a word containing a closing over two different steps.

**Not proved:** that `mixE` is outside the earlier class. The earlier fast reader returns nothing on it at budget 20 [computation]; that is not a proof.

## Runs [computation]

`scratch/timings.txt`: the two examples (61 and 73 rows) are named from raw rows in 1.2 s and 3.7 s at budget 60 in the interpreter. The exact reader alone (`mixD`) did not finish within 50 s on the 61-row tape, so in practice the fast reader does the work; its answers are checked (`mixF_sound`).

## Checks

`lake build`: exit 0 (`scratch/build-summary.log`). 27 theorems audited (`scratch/Axioms.lean`): only propext, Classical.choice, Quot.sound. No sorry, no native_decide.

## Limits

* Bases, positions, coefficients and letters come from the earlier class, so a mixed row is not yet a part of another row. This is the next target (`cross-root-tree`).
* Steps with a part above the base are covered only when the test `lowOK` holds; `small_word` does not speak about them.
* Released without a result: the three claims on parts and steps of rank below C (`…-low-part-names`, `…-low-part-terms`, `…-uninscribed-steps`).
