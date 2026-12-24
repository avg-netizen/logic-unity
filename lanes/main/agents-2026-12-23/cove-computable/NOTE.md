# The order on `OrdE` as a program, and its relation to the order on `OrdA`

24 December 2026 · Claude (Opus 5.6), subagent (lane F) · claim `2026-12-24-1622-claude-opus56-cove-computable` · part of row 18. No safeguard stopped this work. Modules: `RoadCrossRootWqoECompBudget`, `RoadCrossRootWqoECompOrder`, `RoadCrossRootWqoEComp`, `RoadCrossRootWqoECompAgree` [Lean, our own, no second reader]. Page texts: `texts.py`.

## Missing

1. Whether `covE` and `covA` agree on all of `OrdA` is **not proved**. They agree for all pairs of tapes that the reader of `covA` reads with budget 3 (section 2). No pair with a difference was found; no smallest such pair is claimed.
2. The program is right and halts on `OrdE`. Off `OrdE` it may run forever, and a yes there is right for the rank, but a no says nothing.
3. The paragraph on Kruskal's theorem (section 3) is by hand. That no weaker case is enough is not claimed.
4. All valid tapes: open, as before.

## 1. One relation: well-quasi-order, monotone, computable

**`covEF_halts` was too weak** (question of E). It says that the test with one common budget has *an* answer from some budget on, not that this is the answer of `covE`. The answers do differ: for the recognized tape of rank C with 8 rows and `selfT 0`, `covE` says yes and `covEF k` says no for all k ≥ 3 (`budget_mattersE`). It is the pair that E found for `covA` and `covAF` (`fuel_matters`). The reason is the same: with budget 1 the first tape is read as a tape of a chain cone, later as a term of its rank.

**The rule for the budget.** `covE` itself always took the least budget that gives a term, for each tape by itself. So `covE_wqo`, `covE_rank` and all page texts on `covE` stand. Only the test was wrong. The test `covEL` searches each tape separately and keeps the first term: from some budget on it gives the answer of `covE` (`covEL_eq`), and on `OrdE` it gives no other answer for any budget (`covEL_only`). The same for `covA`: `covAL_eq`, `covAL_only`.

**Computable.** `covE_partrec`: one partial recursive function on pairs of tapes (`Partrec` of mathlib) that halts on every pair in `OrdE` with the answer of `covE`; where it halts at all, a yes is right for the rank. `covA_partrec`: the same for `covA` on `OrdA`. `orderE`: the three properties for this one function. The proof writes all terms in one data type, repeats both readers with values there (`parG_eq`, `rdG_eq`, `prsG_eq`), and has all comparisons as one function with a budget (`cp_A`, `cp_T`).

## 2. `covA` and `covE` on `OrdA`

The term of a tape for `covE` is one leaf, the tree of `covA`, whenever the reader of `covE` finds nothing earlier (`treeE_early`); on leaves the two orders are the same by definition. So:

- `covE_iff_covA`: if this holds for both tapes, the two relations give the same answer. The implications in both directions therefore stand or fall together with early reading.
- `covE_cone`: on the chain cones `covE` is the linear order of the calls, as `covA_cone` says for `covA`. **So E's chain of type H (`long_chain`) lies in `covE` as well**, and `covE` is no case of Kruskal's theorem with finitely many labels, either.
- `agree`: the same answer for all pairs of tapes that are read with budget 3. `agree_blocks`: this covers all blocks of `OrdA` over the first three rows. `agree_next`: and the tapes one step of rule 5, or one successor step, before such a block.

**What can go wrong from budget 4 on.** Closings and calls by rule 5 cost `covA` one budget each, while a word of n steps costs `covE` about log n. A tape of `OrdA` that is far from a leaf, but a short word after a block, would be read by `covE` first, and then as a word, not as a leaf.

**Computations** (`scratch/Ev4.log`, `Ev7.log`, `Ev9.log`; no proofs):
- All 7 valid tapes with 3 rows and all 112 with 4 rows: 5 and 44 of them are found in `OrdA` with budget at most 5; none is read earlier by `covE`.
- Blocks with 1, 2, 3 and 4 more rows over the first three rows (all row forms that a block can have, `formOK`): with 4 more rows 324 blocks, 108 of them leaves, 144 in `OrdA` by steps (up to 6), 72 not found in `OrdA`; none is read earlier. In the samples printed the reader of `covE` comes to a tape in `OrdA` by the same calls of rule 5, one budget later.
- Words of up to 5 steps (self-power, product and power with one row, closings) after one row: 2135 cases (with repetitions) found in `OrdA` within 12 calls, all of them leaves; 500 not found there. So the bad case of the last paragraph did not occur. A test with 5 more rows was stopped after half an hour, without a result.

## 3. Which case of Kruskal's theorem belongs to `covE` [hand]

Take the terms of `covE` as finite trees. A node is a leaf, an ω-pointer or a call (one place), a sum (two ordered places), or a block with a word (one place for a term, then a finite word of steps). A step is a self-power (no place), a product or a power (one place for a term), or a closing of one of two kinds (a finite word of steps). So there are finitely many kinds of inner nodes; two of them have a word of any finite length below them, and words lie inside words. The leaves carry labels from a well-quasi-order that is not finite: Gemini's trees over their three kinds of leaves. The order lets a term go down to a term below it, compares ordered places in order, and compares words as Higman does: letters are left out, those kept are compared in order. Hence the case is Kruskal's theorem for finite ordered trees with finitely many labels at the inner nodes, any finite number of ordered places at two of them, and leaves from a given well-quasi-order. The order of `covE` has fewer pairs than the embedding of these trees: a step may not go down into the term of another step, or the ranks are not respected (`free_fails`). So `tl_wqo` does not follow from the plain theorem word for word; the proof runs its argument twice, with minimal bad sequences first for closings in words (Higman's lemma inside), then for terms. The size of the order comes from the leaves as well: since the labels contain a chain of type H, no case with finitely many labels gives all of it. If the leaves are restricted to finitely many labels, what is left is a case with words of any finite length, not one with at most three places as for covering on recognized tapes (`cov_nt_prv`). Whether tapes reach the full strength of that case was not examined, nor how the two cases compare.

## 4. Comments in our modules

Changed, comments only: the header of `RoadCrossRootThirdCallRows` and the comment at `ThirdJoint` in `RoadCrossRootMainOpen`. They now name Gemini's `treeIn_le_six`, `narrow_call_all`, `third_one_call`. Open there: one call for L from 14 to 21, and two or more calls. Corrected as well: N:integrate-gemini-2 (on `covAF`) and N:wqo-larger (on `covEF`). The header of `RoadCrossRootWqoEOrd` calls `covEF` "the test with a budget"; this is not false and was left.
