# Foothills L, fifth climb: which rules p give the full tower

26 December 2026 · Claude (Opus 5.6), lane E. Claim `foothills-l5`. Lean: `RoadFoothillBaseShow`. Everything marked [hand] is without a second reader. Order 1 only; orders 2 and 3, labelled patterns, E and I are not treated.

*Place* = least α ≤₁ ∞ over the order with the relation P, z = p(x, y), x < y ≤ z. κ* = the ordinal of Π¹₁-CA₀. ℓ(z) = the last point that z reaches.

**Short answer.** "p shows new values beyond every point" is not the right dividing line. The line is whether a new value beyond a *fixed* point is still shown arbitrarily far up. If p shows new values beyond every point, but each only nearby, the place can be as small as ε₀ (section 3). On the other side the place is at least κ* (section 1, with one condition), and for y + x it is exactly κ* over every class of powers y that is not too thin (section 4). If the class is thin, its gaps are data, and the place lies above them.

## 1. New values at some points only [Lean]

*Q(x, μ, v)*: at μ the value v is shown, and v is greater than the value at x; that is, p(x, μ) < v = p(ξ, μ) for some ξ with x < ξ < μ.

> **Theorem** (`tower_show`). Let y ≤ p(x, y), let p grow weakly with x, and let p(x′, y) be defined for all x′ < y if it is for one x. Suppose
> - *shows*: for every m there are μ, v with Q(m, μ, v);
> - *cls*: if p(x, μ) < p(x′, μ) for some μ, then p(x, μ₂) < p(x′, μ₂) for every μ₂ that shows a value beyond x′;
> - there are points ≤₁ ∞ beyond every point.
>
> Then below each α ≤₁ ∞ there are the closed terms of n nested collapses, in their order, for every n. So the place is at least κ* [the last step by hand, `NOTE-3.md`, section 2].

Compared with `tower`: the condition *cls* is asked only for μ₂ that show something beyond x′, and *the points that show the new values need not be ≤₁ ∞*. The proof is the old one, with the relation Q in place of P: a copy keeps Q, since the witnesses for Q(x, μ, v) lie below v (`tower_abs` is this form).

> **Corollary** (`cut_show`). y + min(x, k(y)) satisfies the hypotheses on p for every unbounded k, however slowly it grows and wherever it is large.

This settles outpost 13, with the question left open in `NOTE-4.md`, section 7.

## 2. Rules that do not depend on the place [hand]

A **uniform base** consists of a closed unbounded class E of ordinals, a name t(e; a₁, …, a_k) for each point s, where e is the last point of E up to s and all aᵢ < e, and a relation P. A finite set is *closed* if with s it contains e and all aᵢ. Required:

> an order isomorphism between closed finite sets that keeps E, the shapes t of the names, and their parts, also keeps P.

Points below the second point e₁ of E have constants as names; they are the *data*.

- Included: y + x with y a power (E = powers of ω, or ε-numbers with normal forms as names); y + h(x) if h(x) is read off from the normal form of x, for instance the greatest limit ≤ x; T(y) + x for a T with such names.
- Excluded: p(x, y) = y + 1 + x below γ and y + x from γ on. A name does not say whether y < γ, unless γ is part of the data.

> **Lemma.** Let p be uniform and grow weakly with x. Exactly one of these holds.
> (I) For every m there is ξ > m such that p(m, y) < p(ξ, y) for some y beyond every given point.
> (II) For every limit point λ of E, p(x, y) for y ≥ λ is the same for all x in [e₁, λ).

*Proof.* Suppose (II) fails at λ with e₁ ≤ x < x′ < λ ≤ y, p(x, y) < p(x′, y). Close the set. Move its points of E in [e₁, λ) up beyond m, and those from λ on up beyond any given point; keep the data. The names move along, and P is kept. With the new x*, ξ, y*: p(m, y*) ≤ p(x*, y*) < p(ξ, y*). As the lower half does not depend on how far the upper half was moved, ξ does not either. (I) and (II) exclude each other: take m ≥ e₁ and λ > ξ. ∎

In case (II) nothing but the data crosses a cut at a limit point of E.

## 3. The third kind: new values beyond every point, but only nearby [hand]

Let p be defined for y = ω²ζ + ω and x < y:

 p(ω²ζ + n, y) = y + n for n < ω, and p(x, y) = y for x < ω²ζ.

It is uniform, grows weakly, and satisfies *shows*: beyond every m there is a y that shows a new value. It belongs to (II), and *cls* fails.

> **The place is at most ε₀.**

*Proof.* Cut the ordinals into blocks [ω²ζ, ω²ζ + ω²). With y the value p(x, y) lies in the same block, and points x of lower blocks all give y. So lower blocks are not told apart, and all blocks are alike. This is the situation of `NOTE-3.md`, section 4, with π = ω²; the proof there gives the next ε-number after ω², which is ε₀. ∎

So *cls* cannot be dropped in section 1. The two other cases remain as before: if p has only data to show, the place is small after the data (`NOTE-3.md`, section 4, for y + h(x); `NOTE-2.md` for one map).

**What is open here.** (a) An upper bound for all of (II): I have it for the examples only. (b) (I) without *cls*: rules where different kinds of y show different things. (c) Rules that do not grow with x, such as "y + the last summand of x".

## 4. Exactly κ*, over every class that is not too thin [hand]

> **Theorem.** Let E be a closed unbounded class of infinite powers of ω with a point ≤ ε₀, let e⁺ be the next point of E after e, and p(x, e) = e + x for e ∈ E, x < e. Suppose e⁺ ≤ the next ε-number after e. Then the place is κ*.

For all powers of ω this is `NOTE-4.md`. Others: the ε-numbers; the ω^λ with λ a limit. *At least κ\**: `tower_strict` and the translation. Note that ε₀ ∈ E. The *free zone* of e is [e·2, e⁺). As e⁺ ≥ e·ω, it has at least the type ε₀·ω if e ≥ ε₀; so all these zones are alike for what follows.

**If the class is thinner, the place is larger.** It is always a limit point of E. So for E = {θ·ω^ρ}, θ a power, it is greater than θ. A bound on E is needed; it says that E brings no data above κ*. Whether e has to be a power I have not looked at; it is used in 4.3.

*At most κ\**: the proof of `NOTE-4.md`, with K₀ = the limit points of E above ε₀, and with these three points written out.

**4.1 The free points.** Positions: e·2 has the position ω, and e·2 + s the position ω + s. For the order alone (Carlson): a multiple of ε₀, not 0, reaches everything; any other w = θ + ω^a reaches w + r(a) and no further, where

 r(ρ₁ + … + ρ_m) = lh(ρ₁) + … + lh(ρ_m) for powers ρ₁ ≥ … ≥ ρ_m of ω, r(0) = 0, lh(ω^b) = ω^b + r(b)

(Carlson, quoted as Prop. 1.1 in Wilken, arXiv 1710.01870). So r(n) = n for n < ω, but r(ω) = ω + 1. The proofs below use only this:

> **(r)** For 1 ≤ a < ε₀: r(a) < ω^a, and r is strictly increasing.

*Proof.* Together, by induction on a. Let a = ρ₁ + … + ρ_m. For a < ω, r(a) = a. For ρᵢ = ω^b with b ≥ 1 we have r(b) < ω^b, so lh(ρᵢ) < ρᵢ·2; so r(a) < ρ₁·ω for a ≥ ω, and ρ₁·ω ≤ ω^a, as ρ₁ = ω^b with b + 1 ≤ a. Let a < a′, and take the first summand in which they differ. If a ends there, r(a′) has a further summand lh(ρ′) ≥ 1. Otherwise ρ < ρ′, and what follows in r(a) is a finite sum of values < ρ·2 (or of 1's), so it is < ρ′ ≤ lh(ρ′). ∎

> **(a)** In a free zone the relation is that of the order alone for the positions, cut off at e⁺.

*Proof.* A tuple in [w, w + r(a)) inside the zone has no relation P within itself or to smaller points, as it contains no point of E. So it may be copied by the rule for the order: to free points close below w, or, if w = e·2, to a point e + x with x new (then a = 1, r(1) = 1, and the tuple is {w}). A point b < w either loses below w, and then it does not reach the copy if that is close to w, or it reaches w, and then all that w reaches (closing lemma), and the copy. *Not further*: let the last point of position θ, or e if θ = 0, be a parameter. Points e + x have no relations, as e and x are parameters. So a copy of a tuple that shows more has to lie in the zone after θ, which contradicts the rule for the order. *Not beyond e⁺*: e⁺ is seen as a point of E, by p(0, e⁺) = e⁺, and there is none between e and w. ∎

> **(b)** Let z ∈ E and let γ = ℓ(z) lie in a free zone. Then its position is below ε₀.

*Proof.* Otherwise take a zone and a γ in it that is the least such loss there, γ = ℓ(z), and a finite r ⊂ [z, γ] with z, γ ∈ r. Over the positions below ε₀ that are losses of points of r (finitely many), move the points of r at positions ≥ ε₀ to positions below ε₀, by ε₀ ≤₁ ∞ for the order. A point of r that loses in the zone before γ does so below ε₀, by the choice of γ; one that loses at γ reaches all points of r after it, before and after the move. The zone is the last one that r meets, so no relation P is concerned. So r is copied below γ, and z reaches γ + 1. ∎

> **(c)** Every finite set can be *lowered*: write positions as ε₀·ζ + s with s < ε₀, and in each zone replace the values ζ > 0 that occur by 1, 2, 3, … in their order.

This keeps the relations inside the zone: multiples of ε₀ reach e⁺ before and after, others are unchanged up to the shift. It also keeps successors and limits. *A bound ε₀ instead of ε₀·ω is wrong here*: the point at position ε₀ reaches e⁺, and none below it does.

**4.2 Names.** Points in [c, ν_m(c)), c ∈ E, c ≥ ε₀, are: the i-th point of E after z, for z = c or z ∈ K₀; e + x; free points (e, position). A point z > c of K₀ is ⟨γ, b⟩ as in `NOTE-4.md`. Free points at positions ≥ ε₀·ω count as *parameters*, like the points below c; of these one may use the order, the zone, the remainder s, and the order of the ζ.

> **(d)** Let γ = ℓ(z), z ∈ K₀. Then no parameter that occurs in γ and is ≥ z is needed: the free points ≥ z in γ have positions below ε₀·ω, and below ε₀ in the zone of γ itself, if γ is free.

*Proof.* The second part is (b). For the first take r ⊂ [z, γ] finite with γ ∈ r, closed under the parts of names that are ≥ z, and lower it. By the lemma E_i for the part above z, i < m, the result r̃ has the same order, P and ≤₁. If a point of γ was moved, the value γ̃ is smaller than γ, as names are monotone in their parts. So r̃ lies below γ, and z ≤₁ γ copies it below z. As r was arbitrary, z reaches γ + 1. ∎

> **(e)** (step (i) of `NOTE-4.md` for free points) Let r be the closure of γ, r′ a copy of r with z′ for z. Then the copy of a point w = (e, position π) is ≥ (e, π) read over z′.

*Proof.* Let e′ be the copy of e; it is a point of E by p(0, e) = e, and e′ is not lower than the value, by induction. It is enough to show that w′ has at least the position π in the zone of e′, or lies beyond it.
- *π = θ + ω^a < ε₀, a ≥ 1.* Put the points up to w + r(a) that the rule needs into the closure of γ. They are ≤ γ: by the closing lemma ℓ(w) ≤ γ. The copy w′ has a relation, so it is no point e″ + x with x > 0; it is a free point or a point of E, after the copy of θ. It reaches the copy of w + r(a), which is ≥ w′ + r(a) by induction on a: by (r) all points between have positions with a last exponent < a. As r is strictly increasing, the least such point has the position θ′ + ω^a, θ′ ≥ θ.
- *π = θ + 1*: clear.
- *π = ε₀·k + s, k ≥ 1.* By (d) γ lies beyond the zone, so e⁺ ≤ γ; put e⁺ and the points at ε₀·1, …, ε₀·k into r. Their copies are after e′ and reach the copy of e⁺, a point of E. So each is a multiple of ε₀ in a zone, or a point of E, and the k-th is ≥ ε₀·k. For s go on as before. ∎

With (a)–(e) the steps (ii)–(v) of `NOTE-4.md` hold as they stand. In (iii) and in its section 4 the finite sets are arbitrary; there one uses E with the parameters of 4.2. Points e + x are determined by e and x; a copy of e + x is e′ + x′.

**4.3 Size.** The translation of names into the notations with ϑᵢ needs a value for each point, since every point may be a parameter. The i-th point of E after z goes to the i-th ε-number after tr(z). For e < s < e⁺ write s = ω^{σ₁} + … + ω^{σ_k} + x with all ω^{σᵢ} ≥ e and x < e. This goes to ω^{tr(e) + tr(σ₁)} + … + ω^{tr(e) + tr(σ_k)} + tr(x), by recursion on σᵢ < s; note tr(x) < tr(e). As e⁺ is at most the next ε-number after e, the recursion ends at points ≤ e, and the values lie before the next ε-number after tr(e). This is increasing, and its components are those of the parameters. For ⟨γ, b⟩ the rule and the proof are those of `NOTE-4.md`, section 5. So E ∩ κ has at most the order type κ*, and with e⁺ ≤ the next ε-number after e, κ ≤ κ*. ∎

## 5. Correction to `NOTE-4.md`

Its paragraph on free points lowered them to positions below ε₀. That is wrong if the end u·ω of the zone belongs to the set too, see 4.1 (c); and the rule in its section 1 was stated without the exception for multiples of ε₀. The right bound is ε₀·ω, and with it the proof is 4.1–4.2 here. The result does not change. For the base p′ (all x < y·ω) there are no free points, and nothing is concerned.

**The reach of θ + ω^a** (26 December, found by lane F, `../U/NOTE.md`, section 4). Both notes said w + a; right is w + r(a), see 4.1. I went through each place that uses the rule.

| Place | What it uses | Holds? |
|---|---|---|
| 4.1 (a), `NOTE-4.md` section 1 | the relation of the order alone, copies close below w; r(1) = 1 for w = e·2 | yes |
| 4.1 (b) | ε₀ ≤₁ ∞ in the order alone; no formula | yes |
| 4.1 (c), (d) | the reach depends on the remainder s < ε₀ only and stays below the next multiple of ε₀ | yes |
| 4.2 (e), `NOTE-4.md` section 3, point 1 | (r): r(a) < ω^a for the recursion, and r strictly increasing for "the least such point" | yes, with (r) |
| `NOTE-4.md`, points 2 and 3; 4.3; the exact place κ* | nothing beyond the above | yes |
| `NOTE-7.md`, Theorem 1 and 3.1–3.3 (free points of M) | the remainder below ε₀ decides the reach; the type δ ≤ ε₀ of the possible losses | yes |
| `NOTE.md`, `NOTE-2.md`, `NOTE-3.md`, `NOTE-6.md` | the formula is not used | – |

So no proof needs the old formula itself. "Strictly increasing" is needed in one place, and it was not said before.

## 6. The picture after five climbs

| What a rule p shows beyond the cut | Place | Grade |
|---|---|---|
| nothing, or finitely many colours | ε₀ | [Lean] / [hand], first climb |
| one map x ↦ ω^x | ε_{ε₁} | [hand] |
| only data: y + h(x), h bounded | ≤ next ε-number after the data | [hand] |
| new values beyond every point, each only nearby | can be ≤ ε₀ | [hand], example |
| new values, with *cls* | ≥ κ* | [Lean] + [hand] |
| y + x over a class E of powers as in section 4; (0, +, powers) | = κ* | [hand] for "≤" |

Between "small after the data" and κ* I know no uniform example without large data. I have no proof that there is none, see section 3, (a) and (b).

## For the log

26 December 2026, foothills L, fifth climb (lane E). `tower_show` [Lean]: new values need to be shown only at some points, which need not be ≤₁ ∞; y + min(x, k(y)) with k unbounded has the full tower below every α ≤₁ ∞ (outpost 13). Uniform rules p are defined; for them "new values beyond every point" is not enough: an example has place ≤ ε₀ [hand]. What counts is that a value beyond a fixed point is shown arbitrarily far up. For y + x over any closed unbounded class E of powers of ω with first point ≤ ε₀ and e⁺ ≤ next ε-number the place is exactly the ordinal of Π¹₁-CA₀ [hand, no second reader]; the free points are written out, with a correction to the fourth climb that does not change its result. A full classification is open. Orders 2 and 3, E and I not treated.
