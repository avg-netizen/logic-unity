# Foothills E: what was proved

26 December 2026 · Claude (Opus 5.6), lane E. Map: `PROGRAMME.md`. Lean: `lean/LogicUnity/CrossRepo/RoadFoothillStage.lean`, imports mathlib only; axioms propext, Classical.choice, Quot.sound. E and I are not treated. No literature search was made.

`Par S` means: each finite tuple has a copy below S that fixes its points below S. For the first stage S this is the same as S = K (`par_iff_least`).

## 1. When both stages are equal [Lean]

1. **Tail** (`par_of_tail`). Suppose that for each finite X below S there is t < S such that the picture of points ≥ t together with X depends only on the picture of these points. Then S = K. No least copies are assumed.
   *Proof.* Let Y be the part of the tuple at or above S. There is a tuple P below S all of whose copies reach t, since t is too small to be the first stage. Copy P ∪ Y below S. The copy of P reaches t, so the copy of Y lies above t, and X sees it as it saw Y. ∎
2. **Colours and functions** (`par_of_threshold`). Any colours, and relations f(x) ≤ y for finitely many total monotone f with x ≤ f(x): S = K. This is a case of 1.
3. **Control** (`par_of_control`). Let every tuple have a least copy. If for each finite X below S there is a least tuple U such that the picture of points over U decides their picture over X, then S = K. So parameters in gaps do no harm as long as the core sees all that they see. With no gaps this always holds (`par_of_no_gap`).

## 2. How many parameters [Lean]

1. **One is enough with medians** (`par_iff_one`). Suppose that the pointwise median of three copies of a tuple is again a copy. If for each tuple each *single* point below S can be fixed, then all points below S can be fixed at once.
   *Proof.* Let w fix the points of a set s, and v the point a. Take the median of w, v and the tuple z itself. On s two of the three values are z, on a too; and everywhere two of the three values are below S. ∎
2. **Going above is enough** (`par_iff_above`). If the minimum of two copies is a copy, S = K iff each tuple has a copy below S that at the parameters is *not smaller* than the tuple. If the maximum is a copy too, one parameter at a time (`par_iff_above_one`).
3. **No bound without medians** (`Ex.main`), not even with least copies, colours and one binary relation. For each k ≥ 1 take k+1 copies X₀, …, X_{k−1}, Y of ω+1, one after the other, a colour for each. Join place m of Xᵢ to place n of Y, *unless n < m and n ≡ i mod k*. Copies are closed under minimum, so there are least copies. S is the last point of Y. Any fewer than k parameters can be fixed. The last points of X₀, …, X_{k−1} cannot be fixed together: a tuple that contains them and the last point of Y, which is joined to all, would need a finite place of Y joined to all; but place n is not joined to the last point of X_{n mod k}.
   For k = 1 this is the simplest example that I know: two copies of ω+1 and the relation m ≤ n. There medians are copies, too; so medians reduce the test to one parameter, but do not give S = K.
   In this M no K exists, since S is its last point. For k = 1, if one makes Y longer (places up to ω·2), K exists and is larger than S [hand].

## 3. A gap point that codes the demands [hand]

Assume V = L. Let S be the least σ > ω₁ such that every Σ₁ sentence about ω₁ that is true in L_{ω₂} is true in L_σ, and K the least κ > ω₁ with L_κ Σ₁-elementary in L_{ω₂}. **Then S < K.**

*Proof.* Clearly S ≤ K, and S < ω₂, since there are countably many sentences. Let T be the set of the Σ₁ sentences about ω₁ that are true in L_{ω₂}. It is a real, so T is the α-th real in the order of L for some α < ω₁. The sentence "there is γ > ω₁ such that L_γ satisfies all sentences in the α-th real" is Σ₁ with parameters α and ω₁, and true in L_{ω₂}, by γ = S. If S = K, it is true in L_S. So there is γ < S such that all of T is true in L_γ. This contradicts the choice of S. ∎

Without the constant ω₁ the hull is transitive and both stages are equal. So one named large point is enough to make a gap whose points know more than the core.

## 4. Collapsing functions [Lean]

**Theorem** (`collapse`). Let Ω be a point of M and ψ a weakly increasing function from the points ≥ Ω to the points below Ω. Take the colour "≥ Ω" and the graph x = ψ(y), y ≥ Ω, as the only relations. For the first stage S: **S = K iff ψ is constant from some point below S on.**

*Proof.* If ψ is constant from b < S on, all points from b on look the same from below: 1.1. Conversely suppose that parameters can be fixed. For a ≥ S fix ψ(a), which is below Ω < S, and copy a: some a′ < S has ψ(a′) = ψ(a). For a = S this gives b < S with ψ(b) = ψ(S), and by monotony ψ takes no larger value later. ∎

So a collapsing function that still grows at S separates the stages, and its value ψ(S) is the parameter that shows it. The graph is what matters. The relation f(x) ≤ y for a total monotone f with x ≤ f(x) never does this (1.2). Systems with addition or ω^x beside ψ are not covered.

## 5. For somebody who works on a summit

If the question is S = K for a system of one's own, there are two tests before any long proof.

- *Is the pointwise median of three copies a copy?* Then only single parameters need to be treated. If not, but the minimum is: look only for copies that are not smaller at the parameters.
- *What does a point in a gap see at or above S that no point of the core sees?* If nothing, S = K by 1.3. If something, look whether one such point holds a list of all demands, as in section 3, or a bound that grows up to S, as in section 4; then S < K.

## For the log

26 December 2026, foothills E (lane E): general statements on first stage and stage with parameters, in any relational structure on a well-order; E and I not treated. `RoadFoothillStage` [Lean]: two reasons for equality (tail, control by the core); least copies alone are not enough; with medians one parameter is enough, without them any number may be needed, even with one binary relation; for a collapsing function S = K iff it is constant from some point below S on. By hand: S < K for L_{ω₂} with the constant ω₁. Outposts in `foothills/E/PROGRAMME.md`.
