# The order read from the tapes, on `OrdB` and `OrdE`

24 December 2026 · Claude (Opus 5.6), subagent · part of row 18 of `BLOCKED-OPUS56.md` · claim `2026-12-24-1557-claude-opus56-wqo-larger`. No safeguard stopped this work.

**Answer.** Yes for both classes, in Lean, without hypotheses: on `OrdE`, so also on `OrdB`, there is a decidable relation that is a well-quasi-order and monotone for the rank (`covE_wqo`, `covE_rank`). It is an order on terms that a program reads from the tape. The two classes needed no weaker version.

## Missing, and weak points

1. **All valid tapes** remain open, also tapes outside `OrdE` with a known rank.
2. Decidable means: a Lean function with a budget, which ends on every pair in `OrdE` (`covEF_halts`). **Corrected 2026-12-24:** its answer need not be that of `covE` (`budget_mattersE` in `RoadCrossRootWqoECompBudget`: `covE` yes, `covEF k` no for all k ≥ 3); the test with the answer of `covE` is `covEL` there (`covEL_eq`). That it is `Computable` in the sense of mathlib is **not proved**.
3. `covE` is not compared with Gemini's `covA` on `OrdA`. The leaves are ordered by Gemini's order, but the reader may take a tape of `OrdA` apart in another way.
4. Tapes of equal rank need not cover each other; nothing is said about this.
5. The order sees the terms, not the rows. It is not a map of rows.
6. The leaves use `GeminiCrossRootRowOrderMonotone` (by Gemini, statements read in N:integrate-gemini-2). The rest is ours; no second reader.

## 1. `OrdB`: going back over rule 5

Rule 5 keeps the rank, so the reader puts **no mark** at such a step: the tape gets the term of the tape it leads to. No label is needed, so nothing can disturb the well-quasi-order. `OrdB ⊂ OrdE` (`ordB_sub`), so `covE` serves both (`covE_wqoB`).

## 2. `OrdE`: words of steps

*Terms:* a leaf (a tree of Gemini's reader), ω-pointer, one call more, sum, and `app t w`, a word w after t. *Words:* lists of steps. *Steps:* the self-power; a product or a power with a term as argument; one closing row, or two (`lap`), over a word.

*The order.* Words are compared as in Higman's lemma, terms as in Kruskal's theorem. A term may go down into every part of a term, also into the arguments of steps. A step may go down only into the word under a closing row, **not** into the argument of another step.

*Monotone in the word.* C's `Law` gives one half: a word does not make the rank smaller (`Law.infl`). **Missing there** was that the effect F of a word is monotone in the rank it starts from, and grows with the word. Both are proved here for all operations (`Nice`, `lim_le`, `lims_le`, `mon`), for ranks above 1; these are the ranks of nonempty blocks.

## 3. The general statement (`RoadCrossRootWqoEGen`, over mathlib alone)

- `tl_wqo`: for finitely many operations and well-quasi-ordered leaves the order on terms is a well-quasi-order. **No condition on the operations.** Proof: minimal bad sequences twice (`mbs`), once for steps and once for terms, with Higman's lemma from mathlib in between.
- `tl_val`: it is monotone for the values if the operations satisfy `Mon`. For a new operation this means:
  - on terms: monotone in each argument, and not below any argument;
  - a step with argument y ≥ 1: its effect is monotone in the start x > 1 and in y, and not below x or y;
  - a closing: it keeps monotone effects that do not go down, is monotone in the effect, and not below it.

So a new operation costs one more label, one lemma of this kind, and one clause in the reader. It must have the fixed shape above (one or two arguments, or a closing over a word).

## 4. A failure

If a step could also go down into the argument of another step, as in the plain form of Kruskal's theorem, the order would not respect the ranks (`free_fails`, `free_tapes`). With X = one row of rank ω, then the self-power, of rank ω^ω:

| tape | rows | rank |
|---|---|---|
| X, then the self-power | 6 | (ω^ω)^(ω^ω) = ω^(ω^ω) |
| X, then the product with X | 7 | ω^ω · ω^ω = ω^(ω·2) |

The self-power of the first would be found inside the factor X of the second, so the first would be covered by the second, but its rank is larger. Both tapes are in `OrdE`. Found by hand; that no smaller pair exists was not examined. For the operations of `OrdE` themselves the condition fails nowhere.

## 5. Checks

`RoadCrossRootWqoEGen` (7b0451c), `RoadCrossRootWqoEOrd` (e0e2ce6); official builds exit 0 (`scratch/build-summary.log`); axioms propext, Classical.choice, Quot.sound; no `sorry`. The root file of CROSS-ROOT does not import `RoadCrossRootWqoEOrd` yet. Page texts: `texts.py`.
