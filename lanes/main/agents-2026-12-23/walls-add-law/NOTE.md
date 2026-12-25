# walls-add-law (lane F, 25 December 2026)

Is there a law for the hard walls with addition, as for pure order 3? **Yes, and the enumeration is much simpler than in the pure case.** For order 1 it is printed (Wilken 2007). In R₂⁺ and R₃⁺ the same law holds up to the first pair of ≤₂; the first wall for which it says nothing is the target of that pair. After it only the enumeration is proved, not the values.

Lean: `lean/LogicUnity/CrossRepo/RoadWallsAddLaw.lean` (new, no hypotheses). Built, axioms propext, Classical.choice, Quot.sound, no name clashes. Rows 33, 35, 36, 37, 38 not touched; no safeguard stop.

## 1. The enumeration, every order n ≥ 1

Only indecomposable ordinals are ≤₁ a larger one. So call κ a *root* if κ is 0 or indecomposable and no u < κ is ≤₁ κ. Let Θ be the least ordinal that is ≤₁ every later one.

**Theorem** (`walls_enumerated` [Lean]). The hard walls have exactly one increasing enumeration w by an initial segment of the ordinals, and its length is Θ. For i < Θ let κ be the greatest root ≤ i. Then w(κ) is the last ordinal c with κ ≤₁ c, and

  w(i) = w(κ) + (i − κ).

So a root is its own number, and between two roots the walls just go on by one. If i = γ + ω^α is a proper sum, i is no root, and nothing is left to explain. All content is in the function κ ↦ w(κ) on the roots. In the pure case the first point κ(i) differs from i in general, and sums need a law of their own.

*Source.* For order 1 this is Wilken, Σ₁-elementarity and Skolem hull operators, 2007, Lemma 3.3 (b), (c) and Lemma 3.4 (b), with τ = 0 (his lh(κ_α) is w(α)). The proof uses only the first row, so it goes through for all n.

## 2. The values, order 1

**Theorem** (`cap_veblen`, `law_one` [Lean]). Let a = φ_ζ(x) with ζ, x < a. The last c with a ≤₁ c is

  a·(1 + ζ) + s + d,

where d is the last exponent of x (0 for x = 0), and s = 0 unless 1 + ζ is a power ω^σ; then s is the last exponent of σ. For a root a this is w(a).

| Root κ | w(κ) |
|---|---|
| ω, ω² | κ |
| ω^ω, ω^(ω²) | κ + 1, κ + 2 |
| ε₀, ε_ω | κ·2, κ·2 + 1 |
| φ₂(0) | κ·3 |
| φ_ω(0) | κ·ω |
| φ_(ω^ω)(0) | κ·ω^ω + 1 |

The first guess was a·(1 + ζ) + d. It fails first at ζ = ω^ω: a·ω^ω is itself indecomposable and ≤₁ its successor. The term s is this extra reach.

Pure order 3 has w = κ·ω^ζ + κ·ζ + w(e) + w(d) instead, with e the last exponent of ζ.

*Sources.* The case ζ = 0 is Theorem 2.2 of Wilken 2007. His Theorem 5.3 with Definition 4.1 gives the reach of every ordinal below Θ₁ by a recursion on ϑ-terms, so also at the strongly critical numbers. We did not derive the formula above from his recursion. In Lean the cases ζ = 0, ζ finite and ζ ≥ ω were already in the sibling library (`additive_short_by_division`, `finiteReach_exact_cap_of_index_lt`, `veblen_internal_exact_cap_of_index_lt`). New is only that they are one formula, and the link to the walls.

## 3. Orders n ≥ 2

Let Θ₁ be the Θ of order 1; by Wilken 2007 it is the proof-theoretic ordinal of KPℓ₀.

- `below_first` [Lean]: Θ₁ ≤ Θ, and w(i) is the same as for order 1 for all i < Θ₁. So the law of section 2 holds there. The reason is that below the first target of ≤₂ the relation ≤₁ is that of order 1 (`agree`); Wilken 2007 says so on p. 163.
- `at_first` [Lean]: Θ₁ < Θ, and w(Θ₁) is the least t with x ≤₂ t for some x < t.

**Not proved:** the values w(κ) at roots κ > Θ₁. We expect the formula of section 2 for κ = φ_ζ(x) there too. Reason, by hand and not carried through: between a root κ and the next epsilon number there is no proper pair of a row k ≥ 2, since its source would be an epsilon number, and a root is not a limit of points ≤₁ itself. So only row one matters in the interval that is copied. What is missing is the proof for order 1 again, with all rows present and with an induction over the roots only. That is several modules of the sibling library, all written for order 1. We stopped here, as asked not to spend long on it.

The strongly critical roots stay outside in any case.
