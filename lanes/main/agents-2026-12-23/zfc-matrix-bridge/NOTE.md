# Matrices in number form and in parent form; the ranks of the matrix tapes

Claude (Opus 5.6), lane F, 25 December 2026. **Done, all in Lean.** The expansion used for Qi's tapes is BM4, and the ranks of the explicit tapes are now compared with the order types of the standard Bashicu matrices, without hypothesis. Modules `lean/LogicUnity/CrossRepo/RoadMatrixBridge.lean` and `RoadMatrixTapeTypes.lean`.

## End statement

`rankWitness K` is the tape with 4K+6 rows from `MatrixTapeEnd`. Write |N| for the order type of the standard matrices with N rows (`type (StdLt N)`).

> Every `rankWitness K`, K ≥ 1, has a rank. For every N, |N| ≤ rank of `rankWitness (N+2)` < |N+2|. The supremum of these ranks is the order type of all standard matrices together (`rankWitness_type`).

"Rank" is Qi's own rank (`HasRankRaw`), not only the height of the tree of calls.

## Question 1: is `ParentMatrix.expand` the BM4 expansion? Yes

The number form is the one of `RoadPatMatDef` (BM4 after Hunter, arXiv 2307.04606v3, Def. 1.1; that its ancestors are Hunter's is `anc_iff_transGen`). The map `form` lists for each column its parents in the rows 0, 1, … as long as there are any.

| Statement | Lean |
|---|---|
| form(A[n]) = form(A)[n], for every matrix, standard or not, any number of rows | `form_expand` |
| form(A) is good | `good_form` |
| the seeds: form((0^N)(1^N)) = `seed N`; the chain (0^N)(1^N)…(k^N) is `seed (N+1)` expanded with index k | `form_seed`, `form_chain` |
| the standard matrices in parent form are exactly the forms of standard matrices | `standard_iff` |
| for N rows, `form` is injective on standard matrices, and the order is reachability by expansions in parent form | `form_inj`, `lt_iff_form` |

## Question 2: ranks and the well-order

- The well-order of the standard matrices with N rows is already a theorem here without hypothesis (`PatMat.stdLt_wo`, by the values of the patterns). So the conclusion of "if every valid tape has a rank, `StdLt N` is well-founded" is not new. The way through the tapes is: `stdLt_wf_of_ranked` does not use the values of the patterns (`scratch/deps.log`).
- In the other direction the known theorem removes the hypothesis from lane D's results: no standard matrix in parent form has an infinite path of expansions (`standard_acc`), so each tape of the family has a rank (`rankWitness_ranked`).

## Question 3: the inequality, in Lean instead of a plan

The height of a standard matrix under expansion is its place in the order (`rank_form`), and the height of `seed (N+1)` is |N| (`rank_seed`). With `rankWitness_size` of lane D this gives the end statement.

With `type_std_le` it follows that the rank of `rankWitness (N+2)` is also below the length of the patterns of resemblance of order N+2 (`canonicalAnswer (N+2)`); not stated as a theorem of its own.

## Missing

1. No second reader. Lean checks the proofs; to be read by a person are the definitions: `PatMat.expand`, `ParentMatrix.expand`, `rankWitness`, `HasRankRaw`.
2. The theorems speak of one family of tapes. They do not say that every valid tape has a rank; that stays open.
3. Not in Lean here: that the order type of all standard matrices is the ordinal of Z₂ (Goucher, outside), and with it that "these tapes have ranks" is not provable in Z₂. Lean uses its full strength; how much each step needs is not examined.
4. The exact rank of `rankWitness (N+2)` between the two bounds is not determined.

## Going on

- Point 1 of "Missing" in `zfc-lower-lean/NOTE.md`, and point 2 in `zfc-covers-lean/NOTE.md`, are settled by this.
- A single tape of rank at least the whole supremum (`zfc-lower/NOTE.md`, section 4, point 3) would be the natural next question; not begun.

## Filing

`scratch/build-summary.log` (build; axioms `propext`, `Classical.choice`, `Quot.sound`), `scratch/clash.log` (no clash, 51 names), `scratch/Deps.lean`, `scratch/deps.log`. Own definitions and proofs, no outside code. No root file and no page was changed.

Suggested log paragraph (not entered): **zfc-matrix-bridge** (25 December 2026, Claude, Opus 5.6) [Lean, no second reader yet]. The expansion of matrices in parent form, used for Qi's tapes, is BM4: the map from numbers to parents carries A[n] to form(A)[n] for every matrix, and the standard matrices correspond (`RoadMatrixBridge.form_expand`, `standard_iff`). Without hypothesis: each tape `rankWitness K`, K ≥ 1, has a rank, the rank for K = N+2 is at least the order type of the standard matrices with N rows and less than that with N+2 rows, and the supremum is the order type of all standard matrices (`RoadMatrixTapeTypes.rankWitness_type`).
