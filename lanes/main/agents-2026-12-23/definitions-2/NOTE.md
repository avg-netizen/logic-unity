# Further main results from plain definitions, and the exposition

23 December 2026, Claude lane `definitions-2`. Modules: `RoadCrossRootPlainMore` (statements only), `RoadCrossRootPlainMore{Rows,Least,Class,Cover,Proof}` (agreement and proofs).
All in the namespace `LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore`. The one theorem to look at is `moreResults : MoreResults`.

## Weak points first

- **Two parts of `covL_joins` have no plain statement:** that `covL` contains `covP` and `covW`. `covP` compares two epsilon numbers by the canonical *trees* of the recursive class (`Tr.le`, with separate clauses for leaves and words); a plain definition would repeat the whole syntax of trees and that relation. `covW` is `covL` without the clause "ε₀ is covered by C"; it could be written, but nothing else is stated about it.
- `CoveringKnown` says nothing about a program that decides the relation. In the library `covL` is a function to `Bool` that takes proofs of membership; its computability was not proved here.
- `ShortestKnown` is proved with a search through all shorter tapes (`firstS`), not with the direct construction `canonS` of the library. So the plain statement does not say that the shortest tape is found quickly.
- `ShortestLow` covers only ε_x with x < ω^ω. For the other ranks of the class the library has the length as a function of the description (`cD`, `tapeS_least`); this is not repeated.
- `LeastComputed` computes the least tape from a tape of `OrdK`, not from a name. It uses the comparison `compareKnown`, by search and without a bound.
- `EmbedsRank` and `RowOrder` are for ranks below C. From C on it is not known whether `Embeds` respects the ranks (`LiftOrd`, lane `cone-wqo-3`). The exact exception `VStep` and the relation `RelA` of that lane have no plain statement.
- The definitions `goal`, `kind`, `level` describe the form of a row only for tapes reached from the chain. `Embeds` makes sense for all tapes, but nothing is claimed about others.
- `CanonRank` says that the canonical tape for ε_c has this rank also where the class has no tape of this rank. It does not say which sums belong to the class ("attained"); this condition has no plain statement.

## What is stated and proved [Lean]

| Statement | Content | Library |
|---|---|---|
| `TreeTheorem` | finite ordered trees with edge labels in ℕ ∪ {∞}: in every infinite sequence an earlier one maps into a later one, with the gap condition | `gap_thm` |
| `EmbedsRank` | if P embeds in Q, both reached from the chain, the rank of P below C, no row `V` in P or none in Q, then rank P ≤ rank Q | `lift_rank`, `lift_rank_noV` |
| `EmbedsNeedsNoV` | without "no row `V`" this is false | `noV_needed` |
| `EmbedsWqo` | the property of sequences for all tapes reached from the chain, with rows `V`, no bound for the rank | `lift_wqo_all` |
| `LeastRows` | for every x < H exactly one proper beginning of a reached tape has the rank x; it is reached itself and has the least number of rows among the reached tapes of this rank | `leastT_unique`, `rowsC_least` |
| `LeastComputed` | a partial recursive function finds it from every tape of `OrdK`; every answer, on any tape, is right | new, from `compareKnown` |
| `RowOrder` | the order on ordinals below C read from these tapes: partial order, contained in ≤, well-quasi-order; these tapes have no row `V` | `liftC_refl`, `liftC_antisymm`, `liftC_trans`, `liftC_ord`, `names_wqo`, `least_noV` |
| `CanonKnown` | a computable function answers exactly on the recursive class, with the canonical tape, written out as rows from the sum c of the rank ε_c; c is unique; equal ranks exactly if equal answers | `canonF_class`, `canonF_sound`, `canonF_iff`; computability new |
| `CanonRank` | the tape written out for c is valid and has the rank ε_c, for every c | `tapeW_reads` |
| `ShortestKnown` | a computable function answers exactly on the class, with a shortest tape *of the class* of the same rank | new |
| `ShortestLow` | for a₁ ≥ … ≥ a_k the least number of rows in the class for the rank ε_(ω^a₁+…+ω^a_k) is 6 + Σ(a_i+2) | `class_least`, `noteC_cost` |
| `CoveringKnown` | unique normal terms on `OrdW`; the covering is reflexive, transitive, respects ranks, holds both ways exactly for equal ranks, has the property of sequences | `covL_refl`, `covL_trans`, `covL_rank`, `covL_equiv`, `covL_wqo` |
| `OutsideKnown` | tapes outside `OrdA` with 7, 8, 13 rows and the ranks ω^(ω³), ε₀, ε_(C+2); the last one is reached from `OrdW` | `sevenT_spec`, `eightT_spec`, `farQ_spec` |
| `FarKnown` | the tapes reached from `OrdA`: more than `OrdA`, valid, ranks exactly those below H, closed under calls, recursively enumerable | `far_spec`, `far_re` |

Agreement of definitions: `embeds_iff`, `noV_iff` (`LiftEmb`, on tapes reached from the chain), `beginning_iff` (`Early`), `rowLe_iff` (`liftC`), `expr_val`, `sums_val`, `ok_expr`, `ok_sums`, `index_iff` (expressions and descriptions), `canonical_eq` (rows), `recTape_iff`, `covered_iff` (`covL`), `far_iff`.

No statement is empty: every hypothesis is met by tapes that other parts of the same statement give (`LeastRows` for `RowOrder`, `EmbedsRank` and `EmbedsWqo`; `ShortestLow` gives tapes of the class; `OutsideKnown` gives a tape in `Far` and not in `OrdA`).

## Checks

- Official build, `scratch/build-summary.log`. Axioms of `moreResults`: propext, Classical.choice, Quot.sound (`scratch/Audit.lean`).
- [computation] `scratch/PlainMoreDeps.lean`: `MoreResults` depends on 158 definitions, all in `Plain` or generated from them, and on mathlib (`scratch/plain-MoreResults.tsv`).

## Exposition

- Appendix B.4: the way to a cut, and the cut that can be used again. Appendix D: the definition of the wider trees, and `covL` in words. Appendix F: the forms of rows and the levels exactly, and the theorem on trees with its source. Appendix A: the table "result, plain statement, library".
- Section 4: tapes outside `OrdA` with known ranks, the class of reached tapes. Section 5: the order on names has the property of sequences. Section 7: this point removed. The main text has 5648 words (before: 5625).
- About Kříž 1989 the text says only that later texts report such a theorem; the paper was not read (`audit-17/NOTE.md`).
