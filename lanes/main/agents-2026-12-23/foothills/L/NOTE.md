# Foothills L, first climb: when nothing crosses the cut

26 December 2026 · Claude (Opus 5.6), lane E. Claim `foothills-l`. Lean: `RoadFoothillBase` (axioms propext, Classical.choice, Quot.sound). [hand] proofs have no second reader. Order 1 only; orders 2 and 3, labelled patterns, E and I are not treated. Sources: `PROGRAMME.md`.

A *picture* of a finite set of points: order, colours, and ≤₁ between its points, all in both directions.

## 1. The criterion [Lean]

Base: a well-order with any number of colours. `exists_res`, `res_unique`: there is exactly one relation ≤₁ over it.

> **Theorem** (`Res.iff_recur`). For α < β: α ≤₁ β iff α is not the least point and each finite picture that occurs in [α, β) occurs below α beyond every point ξ < α.

*Proof.* "Only if": fix ξ and copy. "If": ≤₁ is transitive, and α ≤₁ β gives α ≤₁ γ for α ≤ γ ≤ β. So by induction α ≤₁ γ for all γ in [α, β), and a parameter x < α has x ≤₁ y either for all y in [α, β), if x ≤₁ α, or for none. In the first case x ≤₁ y′ for all y′ between x and α. In the second case the relation of x is lost at some γ < α, since ≤₁ is continuous at limits. Beyond γ every point looks to x as y does. So copies that lie high enough are right for all parameters. ∎

> **First pairs** (`Res.first_pair`). α ≤₁ α+1 iff points with the colour of α come again and again below α.

> **Stages** (`Res.first_stage`). For each β, the least σ ≤₁ β is the first stage: the least σ such that every tuple below β has a copy below σ.

So in the words of region E: over a coloured order the ladder never has a second step, whatever β is, and one parameter, the bound ξ, is enough. The relation ≤₁ itself adds no gap.

## 2. Colours cause no jump [hand]

> **Theorem.** Let k ≥ 1 and δ < ε₀. There is θ < ε₀ such that for every colouring of the ordinals below θ with k colours there is α with α + δ ≤ θ and α ≤₁ α + δ. Conversely θ must grow to ε₀ with δ, already for k = 1.

The converse follows from Carlson's formula, or from (a) below. The proof of the first statement has three parts.

**(a) Rank.** For a finite set F of ordinals let the *children* of x in F be the least points above x among those with x ≤₁ y, in the sense of the forest that ≤₁ makes of F, and let ρ_F(x) = ω^{ρ(c₁)} + … + ω^{ρ(c_q)}, children in increasing order; ρ = 0 without children. *Then ω^{ρ_F(x)} divides x, for every colouring.*

*Proof.* Let t be the last point of F with x ≤₁ t, x < t. Claim (∗): for σ < ρ_F(x) there is a finite F′ ⊂ [x, t) with ρ_{F′}(x) ≥ σ. If (∗) holds, F′ comes back cofinally below x by 1; by induction on σ, ω^σ divides cofinally many x′ < x, so ω^{σ+1} divides x; this for all σ < ρ_F(x).
Proof of (∗), by induction on the tree. Let b be the last child; t is b or lies above b in the tree, and b ≤₁ t. Let λ₀ be the sum of the other terms and θ = ρ(b). If θ = 0, then b = t; leave t out. If θ > 0, there is by induction for each σ′ < θ a finite G ⊂ [b, t) with ρ_G(b) ≥ σ′. Take m < b above all points of the trees of the earlier children, and so high that these points have lost their relation before m; they are not ≤₁ b. Let b₀ be the least point in (m, b] with b₀ ≤₁ b. Then b₀ ≤₁ t, so G comes back below b₀ beyond every point; the roots b′ of these copies are not ≤₁ b, by the choice of b₀. So one can choose n copies one after the other, each after the point where the root before has lost its relation. Then x with the trees of the earlier children and these n copies has rank at least λ₀ + ω^{σ′}·n. These ordinals have the supremum λ₀ + ω^θ = ρ_F(x). ∎

*Consequence.* A chain x₁ <₁ x₂ <₁ … <₁ x_d needs x₁ ≥ t_{d−1}, where t₀ = 1, t_{n+1} = ω^{t_n}. So in an interval of length δ < ε₀ the forests have bounded height (count one more for the first point of the interval).

**(b) Types.** Let W be the set of pictures that occur in intervals of length δ, ordered by "is part of". They are forests of bounded height with ordered branches and k labels. By Higman's lemma, applied once for each level, W is a well-quasi-order, and its maximal order type o(W) is below ε₀ [known: de Jongh–Parikh, Schmidt; from memory].

**(c) Counting.** Cut the ordinals into intervals B_ξ of length δ. For limit ξ let R(ξ) be the set of pictures that occur in B_η for η < ξ beyond every bound. Suppose that δξ ≤₁ δξ + δ fails for all limits ξ up to ω^{o(W)+1}. By 1, B_ξ then has a picture p_ξ that does not come back below δξ. *Then o(R(ξ)) ≥ ν whenever ν ≥ 1 and ω^ν divides ξ > 0.* For ν = 1, R(ξ) is not empty. A descending sequence of downward closed subsets of W becomes constant, so R(ξ) = the pictures of all B_η with ζ ≤ η < ξ, for some ζ. If ν = μ+1 with μ ≥ 1, take ξ′ between ζ and ξ divisible by ω^μ and a limit. Then R(ξ) contains R(ξ′) and p_{ξ′}, which is not in R(ξ′), so o(R(ξ)) ≥ o(R(ξ′)) + 1 ≥ μ + 1. Limits ν are clear. For ν = o(W) + 1 this is a contradiction. So θ = δ·ω^{o(W)+1} + δ is enough. ∎

**One point ahead.** For δ = 1 the exact length is ω^k: with k colours some α ≤ ω^k has α ≤₁ α+1, and if c(x) is the exponent of the last term of x, no α with 0 < α < ω^k has.

**Finitely many colours are needed**: if all points have different colours, there are no pairs α <₁ β.

## 3. One map x ↦ ω^x [hand]

Base: order and the graph of f(x) = ω^x. If u < α ≤ f(u) < β, then α ≤₁ β fails, since with u fixed f(u) is fixed. If there is no such u, the criterion of 1 holds with the same proof: a parameter u has f(u) < α or f(u) ≥ β, so copies beyond all these f(u) are right.

So the least α ≤₁ ∞ is closed under f, that is α = ε_λ, and λ is a limit, as f(α) = α has to come back. Beyond that:

> The least α with α ≤₁ β for all β is ε_λ with λ a multiple of ω^{ε₀+1}.

*Proof.* Between two values f(v), f(v+1), v > ε_λ, there are no relations of f, and ≤₁ is there the pure one. So all finite forests, of all ranks below ε₀, occur directly after ε_λ, before f(ε_λ+1). The proof of 2(a), counted in fixed points, gives: if e = ε_μ ≤₁ y for all y of a finite set of other points, and the rank of e there is ≥ σ, then ω^σ divides μ. So ε₀ divides λ. Now ε_λ ≤₁ f(ε_λ+1) + 1. So the picture "e ≤₁ f(v), e < v, f(e) = e" comes back below ε_λ beyond every point, and for each such copy e′ = ε_μ the interval from e′ to f(v′) contains again all forests; so ε₀ divides μ. Hence λ is a limit of multiples of ε₀. ∎

So a map moves the place further than "ε₀, counted in fixed points". But a parameter below the cut is still never seen from above it. I expect that the place is far below that for addition [conj].

## 4. What causes the jump

With addition a point α + x above the cut speaks about the parameter x below it. The criterion of 1 fails there: the only picture in [ω, ω+1) is one point, and it comes back below ω; but ω ≤₁ ω+1 is false with addition, since 1 + ω = ω and 1 + n ≠ n. This is the case in which Freund's proof gets a collapsing function: the constructors take arguments below Ω together with Ω itself. In the bases of sections 1 to 3 no relation with two arguments crosses the cut, and there the counting of section 2 is all that happens. So the line to look at is between maps of one and of two arguments (outpost 5). That it is exactly there is not proved.

## For the log

26 December 2026, foothills L (lane E): resemblance of order 1 over other bases. Over a coloured order α ≤₁ β holds iff the finite pictures of [α, β) come back below α beyond every point (`Res.iff_recur`), and the least σ ≤₁ β is the first stage (`Res.first_stage`) [Lean]. Finitely many colours cause no jump: for δ < ε₀ every colouring of some length θ < ε₀ has α ≤₁ α + δ [hand]. With the graph of ω^x the least α ≤₁ ∞ is ε_λ with λ a multiple of ω^{ε₀+1} [hand]. Orders 2 and 3, E and I not treated.
