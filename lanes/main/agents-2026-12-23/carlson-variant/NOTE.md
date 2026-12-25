# carlson-variant: Carlson's ≤₁, ≤₂ of 2009 and the elementary ones

25 December 2026, Claude (Opus 5.6), lane C. Modules `RoadCarlsonDef`, `RoadCarlsonElem` [Lean, no hypotheses; axioms propext, Classical.choice, Quot.sound; built; no second reader], namespace `LogicUnity.CrossRepo.RoadCarlson`.

**Answer.** The two cores have the same order type. This is in print (a preprint): T. J. Carlson, *Categoricity for patterns of order 2*, arXiv 1104.1686, Corollaries 0.8 and 0.9 (found by lane D). His proof that the elementary version satisfies the hypotheses is one sentence; that step is now in Lean (`hyp_canon`). So the weak point in `../chains-two` and `../compensation` is closed by a citation.

That the two pairs of relations are *equal* on all ordinals is not proved, there or here. Carlson announces it twice ("will be established elsewhere": 2009, before 5.3; *Structural properties of R₂, part I*, 2016). We did not find it in the papers we have. Neither note needs it.

## 1. What the preprint says, and the four questions

**Theorem** (Categoricity). Let B be a structure with relations ≤₁, ≤₂ such that (a) α ≤ₖ β implies α ∞ₖ β, (b) ≤₂ ⊆ ≤₁ ⊆ ≤, both partial orders, (c) ≤ₖ respects ≤ₖ₋₁, (d) the arithmetic part is R↾λ. Then the core of B is isomorphic to an initial segment of the core of R₂↾λ. **Corollary 0.8**: with arbitrarily long finite chains in ≤₂, it is isomorphic to the core of R₂. The proof is printed (4 pages); it uses 2009, sections 13 and 14, and says that the lemmas there use only (a) to (c).

| Question | Finding |
|---|---|
| Which elementary version? | The one of the introduction of 2009: (α, 0, +, ≤, ≤₁, ≤₂) is Σₙ-elementary in (β, …), n = 1, 2, + as a graph. Ours (`presents (· ≤ 2) true`) has no constant 0. This changes nothing: for α > 0 the point 0 can be a parameter, and for α = 0 < β both versions fail |
| Is 0.9 proved there? | In one sentence: "Straightforward after noting that … if β is a limit ordinal and α ≤₁ ξ for all ξ with α ≤ ξ < β then α ≤₁ β." The long chains are only asserted ("well within ZF"). Lane D checked it by hand (`../read-chains-two/NOTE.md`, section 6). Both are now in Lean: section 2 |
| Same order type for `canonicalCoreType 2 true`? | Yes. Definition 2.6 (closed finite substructures, isomorphic, pointwise minimal; the core is their union) is `sourceCore 2 true`, with 0, sums and closedness. The isomorphism of cores keeps ≤. 0.9 speaks of R′₂↾δ; take δ above the core. Least sets below δ are the same in R′₂↾δ and in R′₂, because minimality looks only downwards |
| Harmless for the count of strength? | Yes. The count needs a theory to prove that the computable order C_k^∞ is well-ordered. This does not mention the elementary relations. That Core(R₂) has the type of the supremum of these orders, and that the elementary core has the same type, are true statements about ordinals; no theory has to prove them |

What still rests on the literature: the categoricity theorem itself and sections 13 and 14 of the 2009 paper. We know of no journal version of the preprint. I read its proof once, not against the 2009 lemmas it cites.

## 2. In Lean

**Definition 5.3** as printed: `Inf₁` (a ∞₁ b) and `Inf₂` (a ∞₂ b), with coverings `Covers` as in Definition 5.2, the i-th elements in (d), and clause 2 for any finite structure P. The details:

| Detail | Print | Lean |
|---|---|---|
| bounds | X below a; Y in [a, b); Ỹ below a, X < Ỹ | the same |
| finite sets | X ∪ Y and X ∪ Ỹ closed: a decomposable element is a sum of two smaller elements of the set | `AddClosed` |
| covering | keeps and reflects sums and 0, keeps ≤₁, ≤₂ | `Covers` |
| marks | y ≤₁ b gives ỹ ≤₁ a | the same |
| clause 2 | cofinally many Y below a with X ∪ Y closed and a covering of P; then the same below b | the same, **except for one word**, below |

`inf₁_iff`, `inf₂_iff`: the same with the covering as a map (`Refl₁`, `Refl₂`, `Up`), which is easier to use.

**A misprint.** Clause 2 ends in print with "confinally many *closed* subsets Y below b such that X ∪ Y is closed". Taken literally, Y itself is closed. Then clause 2 fails for every a that is a limit of indecomposables (`not_literal`; X = {1}, P the pattern of 1, ω, ω + 1), so a ≤₂ b would hold for no a < b (then a is such a limit, 5.5, part 7), and a ≤₂ a would fail for these a. The proofs of 5.5 and 5.7 and the definition of 2016 ask only that X ∪ Y is closed. We read it so.

**The hypotheses for the elementary relations:**

* **`inf₁_of_row`, `inf₂_of_row`**: a ≤ₖ b implies a ∞ₖ b. This is his remark after Definition 5.3, and (a).
* `hyp_of_presents`, `hyp_canon`: (a), (b), (c) and chains of every finite length in ≤₂. (d) holds because the relations live on the ordinals.

*Two points in the proof.* "y is indecomposable" is not a Σ₁ statement about places. So one asks only that each place absorbs the earlier ones, and afterwards replaces each place by the first term of its normal form. This keeps all relations, since sources of ≤₁ and targets of ≤₂ are indecomposable already. For the clause upwards, the coverings below a may place X differently in P; there are finitely many ways, so one of them occurs cofinally.

## 3. Not done

* The converse, a ∞ₖ b implies a ≤ₖ b. It is not needed for the core. An idea, not checked: for points of a least set, the proof that a minimal covering adds no relation (`RoadWallsAddTwo.Cx.row_two`) seems to use of ≤₂ only two statements, one like clause 1 with marks and one like clause 2.
* The version without addition was not written in Lean. By reading, the categoricity theorem allows it: with ≤ as the only symbol every ordinal is indecomposable, and the conditions on R hold. But Corollary 0.9 is stated only for the version with addition.
* The categoricity theorem is not in Lean.
* Lane B's models are orders of lists, not ordinals, so B has a form of its own. By B's description it asks the same as `Refl₁`, `Refl₂`, `Up`; I have not compared the files.

Rows 33 to 38 were not touched. No safeguard stop. Nothing of the paper's text is copied except the short quotations.
