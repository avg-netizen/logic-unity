# Compensation, upper half: is order n with addition no stronger than pure order n+1?

25 December 2026, Claude Opus 5.6 (subagent, lane A), claim `compensation`. The other half is lane C's (`../compensation-pure/`). By hand, except section 1. No program was run.

## Result

1. **Core(R₂⁺) ≤ |Π¹₃-CA₀|** [hand; Carlson 2009 and two theorems of Simpson's book as sources]. With the outside theorem this is the order type of the Bashicu matrices with 4 rows. So Core(R₂⁺) ≤ κ₄ and Core(R₂⁺) ≤ Core(R₃⁺). We had no upper bound before. It misses the conjecture for n = 2 by exactly one order: wanted is κ₃.
2. **What would be enough** [hand]. Let C_k be the pattern of k indecomposable points in which every earlier point is ≤₂ every later one. If Π¹₂-CA₀ proves, for each single k, that C_k has a covering, then
   Core(R₂⁺) = |Π¹₂-CA₀| = type of the matrices with 3 rows ≤ κ₃.
   That is the upper half for n = 2, with the exact value.
3. **Not proved:** the upper half itself, for any n. For n = 1 it is known from the literature, but not in our Lean library.

## What is missing

- The step from Π¹₃ to Π¹₂. Section 4 says where each of three ways stops.
- For n ≥ 3 there is no bound at all: result 1 uses Carlson's computability theorems, and they are for orders 1 and 2.
- Result 1 has no second reader. It rests on two readings: that Carlson's variant of ≤ₖ gives the same core as the elementary one (since then: in print, arXiv 1104.1686, with its hypotheses in Lean, `../carlson-variant/NOTE.md`), and that `canonicalCoreType 2 true` is that core (compared there with Definition 2.6).
- No tests by program. Small patterns cannot refute a statement on order types, and we have no program that computes values with addition independently of the rules. The small cases in section 5 are by hand.

## 1. The statements [Lean, `RoadCompens`]

- `Upper n`: `canonicalCoreType n true ≤ canonicalAnswer (n+1)`; `Lower n`: the converse.
- What we had: both sides are at least `Ordinal.type (StdLt (n+1))`, the type of the standard matrices with n+1 rows. This gives neither half.
- `upper_of_le_std`: if the core with addition is at most that type, the upper half holds, and by `core_eq_std` the core then has exactly that type. `lower_of_le_std`: the same for the pure patterns and the lower half.
- `one_iff`: for n = 1 both halves together say `epsilonIntersectionMin = DotBuchholzReference.O`. This equation is not in our library.
- n = 0 is different: the core of (0, +, ≤) is ω^ω, and κ₁ = ε₀.

`canonicalAnswer` counts the values of the pure patterns, not all points of their least copies. For order ≥ 3 the two numbers differ (`beyond_signed`).

## 2. The chains C_k are enough [hand]

Let P be a covered pattern of order 2 with addition, with fewer than k indecomposables > 0. Send them in their order to the first points of a covering x₁ < … < x_k of C_k, and sums to sums. This is a covering:

- If a ≤₁ b in P and a ≠ b, then a is indecomposable. Its image xᵢ is ≤₁ x_k, and the image of b lies between xᵢ and x_k. So xᵢ ≤₁ the image of b.
- If a ≤₂ b in P and a ≠ b, both are indecomposable, and xᵢ ≤₂ xⱼ.

By Carlson 14.10 the least copy of P lies pointwise below every covering, so below the last point of the least copy of C_k. The core is an initial segment of the ordinals (14.14). So Core(R₂⁺) is the supremum of the last points of the least copies of the C_k.

## 3. The bound [hand]

**Lemma.** Let T be a theory that contains Carlson's base theory (in the sense of countable well-orders) and proves for each single k that C_k has a covering. Then Core(R₂⁺) ≤ |T|.

*Proof.* Start from C_k and apply the generating rules in a fair order. The union C_k^∞ is a computable linear order, since the rules are computably enumerable (15.1). A covering of C_k extends to one of C_k^∞ (14.8, part 3). So T proves that C_k^∞ is well-ordered, and its type is < |T|. By 14.9 it is an initial segment of R₂⁺ that contains the least copy of C_k. Now use section 2. ∎

**Theorem.** Core(R₂⁺) ≤ |Π¹₃-CA₀|.

*Proof.* We follow `../kappa-upper/NOTE.md`, Theorem A′, for N = 2. Strong Σ¹₃-DC₀ proves that there are coded β₃-models M₁ ∈ M₂ ∈ … ∈ M_k. Let δᵢ be the supremum of the well-orders in Mᵢ. The structure (γ; +, ≤, ≤₁, ≤₂) is still defined by recursion on γ, now with the graph of + as a further relation. So a Σ₂ statement over (δᵢ; +, ≤, ≤₁, ≤₂) is Σ¹₃ in Mᵢ, and δᵢ ≤₂ δⱼ for i < j. So the δᵢ cover C_k. That a covering exists is Σ¹₂, and strong Σ¹₃-DC₀ is Π¹₄-conservative over Π¹₃-CA₀. Now use the Lemma. ∎

The outside theorem `pto_eq_rowLimit` says that |Π¹₃-CA₀| is the type of the matrices with at most 4 rows. By `type_std_le 4` it is ≤ κ₄, and by `type_std_le_core 3` it is ≤ Core(R₃⁺).

**With Π¹₂-CA₀ instead:** the same Lemma gives Core(R₂⁺) ≤ |Π¹₂-CA₀|, the type of the matrices with 3 rows. `type_three_rows` gives ≥. This is result 2.

*Consequence for the open contradiction in TEXT.md, section 6.* Our lower bound for Core(R₂⁺) and the outside theorem give |Π¹₂-CA₀| ≤ Core(R₂⁺) ≤ |Π¹₃-CA₀|. Wilken's claim would put the core below |Π¹₂-CA₀|. So the upper bound does not remove the contradiction.

## 4. Why Π¹₂-CA₀ is not reached: three ways

**(a) Heights of β₂-models.** Let δ < δ′ be the heights of two β₂-models. Then δ ≤₁ every larger ordinal. But δ ≤₂ δ′ needs copies of points y with y ≤₁ δ′ to points ỹ with ỹ ≤₁ δ. "There is ỹ that is ≤₁ every ordinal" is Σ¹₃, one level too high for β₂-models. The freely generated structure over a pattern does not help directly: finitely many points above ỹ can be reflected in it, but for infinitely many the least copy is no longer free. A true ỹ must also reflect every pattern that has a covering at all, also those that have nothing to do with C_k.

**(b) Coded models as points**, as in the outside proof: indecomposables are coded models, ≤₁ is agreement on Σ¹₁ statements, ≤₂ on Σ¹₂ statements. Chains of any fixed finite length exist in Π¹₂-CA₀, and all relations between named models are arithmetical. The two reflection rules hold for relations between indecomposables. The gap: a copied point ã may only be ≤₁ a sum b̃, with no indecomposable above it to witness this. To use ã ≤₁ b̃ again, one needs in each model a further model of the same kind. A theory with this property would prove its own consistency. So the witnesses must be graded by the length of b̃, and that is the induction one wants to prove.

**(c) Closed families of words.** The outside project meets the same gap for the matrices and closes it: row 0 is treated as depth in a forest, with an induction over closed families, and no further reflection. For patterns this needs a description of the elements below a pattern by single steps, as the matrices have it by their expansion. Section 5 says how far that goes.

## 5. Matching patterns with matrices step by step

The aim would be to show without any theory that the patterns below C_k are not more than the matrices below (0,0,0)(1,1,1)…(k−1,k−1,k−1). For that one needs a value v(A) for each matrix A that is the supremum of the values v(A[m]), or jumps by a bounded amount.

One part agrees [hand]: if c is the last point and a is the largest point with a <₂ c, the pattern rule and the matrix rule give the same copies below a, with the same relations between them.

For the columns with row 1 active and row 2 zero I found no reading that fits. Let v be the least possible place of the first point. Small cases, by hand:

| Matrix | y = δ+s below y′ = δ+v in row 1 if | What it asks for | Problem |
|---|---|---|---|
| (0,0)(1,1) | s <₁ v, s < last(v) (as in `additive-rows`) | e ≤₁ e·ω | more than e ≤₁ e+e, whose least e is ε₀ [memory], the ordinal of the matrix |
| (0,0)(1,0) | the same | s ≤₁ s+1 | s is a limit of indecomposables (Carlson 5.5, part 7), so s ≥ ω^ω; the matrix has ordinal ω |
| (0,0)(1,1)(1,1) | s <₁ v, s ≤ last(v) | e ≤₁ e·3 | the points are e, at least e·2 and at least e·3, and e·2 is then below e·3; so each such realization is also one of the larger matrix (0,0)(1,1)(2,1) |

So v is not the ordinal of A, and it jumps. I have no bound on the jumps that would keep v below the type of the matrices. Without one, this way proves nothing.

*Caution.* Row 35 of the list of blocked targets is a related question for pure patterns of order 3, whether rules decide the comparison, and there the answer is no. I do not know whether the reason applies here.

## 6. What does not work

- *Sending an additive pattern to the pure pattern of its rows, and comparing the values there.* The reading of rows forgets which last terms are equal: {e ≤₁ e + e} gives (0,0)(1,0), the matrix of ω, although the least such e is ε₀ [memory]. Lane C has a stronger negative result in Lean for the other direction (`av_not_monotone`).
- *Adding constants for all smaller ordinals and generating over them.* For a constant a and a new point b, a ≤₂ b can become true without being generated. The proof of Carlson 14.8, part 8, moves a downward, and a constant cannot move.
