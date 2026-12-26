# Foothills L, second climb: the smallest base with a jump, and the exact place for ω^x

26 December 2026 · Claude (Opus 5.6), lane E. Claim `foothills-l2`. Lean: `RoadFoothillBaseJump`, `RoadFoothillBasePair` (axioms propext, Classical.choice, Quot.sound). [hand] proofs have no second reader. Order 1 only; orders 2 and 3, labelled patterns, E and I are not treated.

| Base | Least α ≤₁ ∞ | Grade |
|---|---|---|
| order alone | ε₀ | literature |
| order, ω^x | ε_{ε₁} | [hand], section 4 |
| order, p(x, y) = y for x < y | ε₀, as for the order alone | [Lean] that ≤₁ is the same |
| order, p(x, y) = ω^y for x < y | ε_{ε₁} | [hand] |
| order, p(x, y) for x < y, strictly growing in x, y ≤ p(x, y) | at least the Bachmann–Howard ordinal | collapse [Lean], size [hand] |

**Answer.** Two arguments are not the cause. The cause is that the value above the cut *shows the order of the parameters below it*: x < x′ gives p(x, y) < p(x′, y).

## 1. The collapse [Lean]

Base: a well-order with a relation P(x, y, z), read z = p(x, y), for x < y only, and possibly only for some y. Assume:

- *up*: y ≤ z;
- *mono*: for fixed y, z grows strictly with x;
- *total*: if p(x, y) is defined and x′ < y, then p(x′, y) is defined;
- *big*: beyond every point there is a μ ≤₁ ∞ for which some p(x, μ) is defined.

Terms: parameters x, the symbol Ω, and sums ω^{a₁} + … + ω^{aₙ} of terms, ordered as Cantor normal forms, all parameters below Ω.

> **Theorem** (`collapse`, for functions `collapse_fun`). Let α ≤₁ ∞. There is a map ϑ from the terms with parameters below α to the points below α such that
> 1. the parameters of b lie below ϑ(b);
> 2. if a < b and the parameters of a lie below ϑ(b), then ϑ(a) < ϑ(b).

*Proof.* A summand ω^a is represented by a point μ with μ ≤₁ p(x, μ), where x represents a. Such a point has room below it for all sums with smaller exponents (`room`): if x′ < x, then p(x′, μ) < p(x, μ), so the pair μ ≤₁ p(x′, μ) can be copied below μ, beyond any given point. So a < b implies that a has a representative below the given one of b (`lower`). Let κ be *good* for b if κ ≤₁ p(x, μ) for some μ > κ and some representative x of b over Ω := κ. By *big*, α is good for each b, and even resembles later points, so a copy gives a good κ′ < α with the same parameters. Let ϑ(b) be the least good κ. For a < b with parameters below ϑ(b) take a representative x′ < x of a. Then ϑ(b) ≤₁ p(x, μ), and p(x′, μ) is smaller, so ϑ(b) resembles a point beyond p(x′, μ), and a copy gives a good κ′ < ϑ(b) for a. ∎

This is Freund's idea (arXiv 2012.10292), with one relation of two arguments in place of all constructors of a dilator. The exponentials are not in the base; ≤₁ makes them.

## 2. Size [hand]

> **Corollary.** Then α is at least the Bachmann–Howard ordinal.

*Proof.* Take the usual notations: 0, sums of powers of ω, Ω, and ϑa for a < ε_{Ω+1}, where ϑa is closed under ω^x. Define [c] < α for each countable notation c, by recursion on its length. For c = ω^{c₁} + … + ω^{cₙ}, not of the form ϑa, let [c] = ϑ(ω^{[c₁]} + … + ω^{[cₙ]}), and [0] = ϑ(Ω). For a let g(a) be the term in which each greatest countable part c is replaced by the parameter [c], and [ϑa] = ϑ(ω^Ω + ω^{g(a)}). (The last sum is a formal term; the theorem does not ask for falling exponents. Countable summands of an uncountable sum count through their exponents.) The arguments for sums are below those for ϑa, since a parameter is smaller than Ω. By 1 and 2, c < d implies [c] < [d], by induction on the sum of the lengths: c < ϑa iff all cᵢ < ϑa; ϑa ≤ c iff ϑa ≤ some cᵢ; and ϑa < ϑb iff a < b with the countable parts of a below ϑb, or ϑa ≤ a countable part of b. ∎

**An example weaker than addition.** p(x, y) = y + x, only for y = ω^ρ and x < y. The graph is definable from order and addition without quantifiers. `add_ok` gives *up* and *mono*. *Big* and the existence of α: on ω₁ the points ≤₁ ω₁ contain a closed unbounded set (closure under copies), which meets the powers of ω. The candidate T(y) + x of the first climb works, too, for every normal function T.

An upper bound is not proved. For full addition the place is the ordinal of Π¹₁-CA₀ [literature]; whether the restriction lowers it is open. (Third climb, `NOTE-3.md`: it does not.)

## 3. Which functions of two arguments do it

> **Dichotomy** (`mono_or_forget`) [Lean]. Suppose the comparison of p(x, y) with p(x′, y), for x < x′ < y, always comes out the same. Then, in a well-order, p is strictly increasing in x, or it does not depend on x.

(Decreasing is impossible as soon as some y has infinitely many points below it.) In the first case section 1 applies. In the second case p(x, y) = f(y): the relation still crosses every cut and is defined for every parameter, but it is only the graph of a map. For f(y) = y the relation ≤₁ is exactly the one of the pure order (`forget`) [Lean]; for f(y) = ω^y see section 4. So for these p there is nothing in between.

**The test `Top` of lane D is not the dividing line** [hand]. As a finite system, y + x with y = ω^ρ is one constructor with two arguments, compared by y first and then by x. It passes `Up` and `Top`, and its closure over α has only the type α^ω (`foothills/J/NOTE.md`, section 4). Yet as a base it gives the collapse. So the smallest tame system is already enough; what is strong is ≤₁ over it. Among the uniform p with y ≤ p(x, y), one can only choose whether x is visible.

*Open:* p that grows weakly with x, for example y + h(x) with h constant on long intervals.

## 4. The exact place for the map x ↦ ω^x [hand]

> **Theorem.** Over the order with the graph of f(x) = ω^x, the least α with α ≤₁ ∞ is ε_{ε₁}.

e_μ are the fixed points of f. The *block* of e = e_μ is [e_μ, e_{μ+1}).

**Coordinates.** Each point y ≠ e of the block has a level n and coordinates (w₀, …, wₙ): y = e + w₀ with w₀ > 0 at level 0, and y = f(v) + wₙ at level n, where v has the coordinates (w₀, …, w_{n−1}). Order: first the level, then lexicographic. f appends a 0. By the criterion of the first climb, a point y ≠ e has relations only to points with the same (w₀, …, w_{n−1}), and there y ≤₁ y′ holds iff wₙ ≤₁ w′ₙ in the pure order.

The *box* of a block is the set of points with all coordinates below ε₀. Its order type, with e, is Σ := ε₀ + ε₀² + ε₀³ + … = ε₀^ω = ω^{ω^{ε₀+1}}. So Σ < ε₁.

**(a) Lowering.** In the pure order ε₀ ≤₁ ∞. So the coordinates of a finite set of points can be moved below ε₀, one level after the other; coordinates below ε₀ stay, order, f and the relations between points ≠ e stay, and no point goes up. A fixed point e_ζ loses its relation exactly at a point of a box or at the start of a block: if there is no such point in [y, y′) and e_ζ ≤₁ y, then every picture in [e_ζ, y′) can be lowered into [e_ζ, y), so e_ζ ≤₁ y′ (induction on y′). Since such places are not moved by lowering, lowering respects the relations of the fixed points, too.

**(b) Upper bound for reaching.** Let y be a point of the box of e_{μ+ν}, or its start, and κ the order type of the box points and block starts in [e_μ, y); that is, κ = Σ·ν + (place of y in its block). *If μ > 0 and ω^κ divides μ, then e_μ ≤₁ y.*
*Proof* by induction on κ. By (a) take a finite q in [e_μ, y) that consists of box points and block starts. Its last point y′ has a smaller κ′, so there are μ′ < μ, beyond every bound, divisible by ω^{κ′}. Move q from e_μ to e_{μ′}, with the same distances of blocks and the same coordinates. This stays below e_μ. The relations of points other than the first are the same, because they depend only on what happens shortly before them (criterion; induction). The first point e_{μ′} resembles y′ by induction, hence all of q, as e_μ does. ∎

**(c) Lower bound for reaching.** Count the rank of 2(a) of the first climb in fixed points: ρ(e) ≥ ε₀ + 1 if e ≤₁ y for a point y > f(v), v > e (section 3 there), and ρ(e) = ω^{ρ(c₁)} + … for fixed points cᵢ as children. The same proof gives: ω^{ρ(e_μ)} divides μ. So for a chain e_{μ₁} <₁ … <₁ e_{μ_d} in which the last point has rank ≥ ε₀ + 1, μ₁ is divisible by ω^{τ_d}, where τ₁ = ε₀ + 1, τ_{d+1} = ω^{τ_d}. The supremum of the τ_d is ε₁.

*At least ε_{ε₁}.* Let e_λ ≤₁ ∞. There are arbitrarily many later points ≤₁ ∞, so chains of every length start at e_λ, and ε₁ divides λ. (α is a fixed point, by the first climb.)

*At most ε_{ε₁}.* Write D = ε₁. By induction on β: every e_{Dη} with η ≥ 1 resembles all points up to β; and a point e_{Dη+x}, 0 < x < D, has the same relations as e_x and none to e_{D(η+1)}. The second part: relations depend only on what lies shortly before, so the segments look alike; by (b) chains of every length lie in each segment beyond x, so by (c) e_{Dη+x} ≤₁ e_{D(η+1)} would imply that D divides x. For the first part take a finite q in [e_{Dη}, β). It meets segments η = η₁ < … < η_k, in parts q₁, …, q_k. Let νᵢ < D be larger than all distances in qᵢ from e_{Dηᵢ}, and than all distances at which the points of qᵢ other than e_{Dηᵢ} lose their relations. Choose, from the last to the first, places e_{μᵢ} with νᵢ < the distance to the next one, and μᵢ divisible by ω^σ with σ so large that by (b) e_{μᵢ} resembles everything up to the end of the last part. All these ordinals are below D, since D is an ε-number. Put qᵢ at e_{μᵢ}. This is a copy, and it can be put below e_{Dη} beyond every point. ∎

**Checks.** (b) with one point per block is the pure order: Σ = 1, and the place is the next ε-number, ε₀. The bound of the first climb (λ a multiple of ω^{ε₀+1}) agrees: f(e+1) has κ = ε₀.

So one map gives "the next ε-number after Σ, counted in fixed points". This is far below the Bachmann–Howard ordinal, so section 1 is a real jump over the ε-numbers.

## For the log

26 December 2026, foothills L, second climb (lane E). Smallest base with a jump: if one relation z = p(x, y), x < y ≤ z, is strictly increasing in x, then any α ≤₁ ∞ carries a Bachmann–Howard collapse of the ε-number after Ω (`collapse`) [Lean], hence α is at least the Bachmann–Howard ordinal [hand]. Example: y + x, only for y = ω^ρ > x. If p forgets x, there is no jump: `forget` [Lean] for p = y; `mono_or_forget` [Lean] says that for uniform p there is no third case. For the one map ω^x the least α ≤₁ ∞ is exactly ε_{ε₁} [hand]. Orders 2 and 3, E and I not treated.
