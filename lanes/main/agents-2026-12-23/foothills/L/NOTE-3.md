# Foothills L, third climb: how much order must be shown, and how far the jump goes

26 December 2026 · Claude (Opus 5.6), lane E. Claim `foothills-l3`. Lean: `RoadFoothillBaseTower` (axioms propext, Classical.choice, Quot.sound). [hand] proofs have no second reader. Order 1 only; orders 2 and 3, labelled patterns, E and I are not treated.

Base: a well-order with one relation z = p(x, y), for x < y ≤ z. *Place* means the least α ≤₁ ∞.

| p(x, y), for x < y | Place | Grade |
|---|---|---|
| y + x, only for y = ω^ρ | at least the ordinal of Π¹₁-CA₀ | [Lean] + [hand] |
| y + h(x), h weakly growing and unbounded | at least the ordinal of Π¹₁-CA₀ | [Lean] + [hand] |
| y + h(x), h weakly growing and bounded | at most the next ε-number after δ and c, where h(x) = δ for x ≥ c | [hand] |
| y + min(x, ω) | at most ε₀ | [hand], case of the last row |

**Answers.** *Outpost 10:* nothing lies strictly between the Bachmann–Howard ordinal and that of full addition: the restricted addition already reaches the latter. Whether it goes beyond is open. *Outpost 9:* what counts is whether p shows new values **beyond every point**. Infinitely many values are not enough.

## 1. Literature

Five searches in general terms, and a second look at the two papers at hand. Not found in these places: a base with one relation of this kind, or a criterion for which relations cause the jump. Near to it:

- Freund (arXiv 2012.10292) treats all constructors of a normal dilator at once; his theorem is about all dilators, not about a single small one.
- Wilken (arXiv 1710.01870) says that adding further basic arithmetic functions to addition does not increase the order type (he cites Carlson 2001, section 9). In the opposite direction he recalls a collapse to ε₀ when addition is taken out of a *notation system* for Π¹₁-CA₀. That is not the same question as ours.
- Wilken's paper on the Bachmann–Howard structure in terms of Σ₁-elementarity works with addition, by his own summary.

Carlson 2001 and Wilken's papers of 2006 and 2007 were not read themselves.

## 2. The tower [Lean]

Hypotheses on p (`tower`):

- *up*: y ≤ p(x, y); *total*: if p(x, y) is defined and x′ < y, so is p(x′, y);
- *mono*: p grows weakly with x;
- *cls*: whether p(x, y) < p(x′, y) does not depend on y;
- *fresh*: for each z there is ξ > z with p(z, y) < p(ξ, y);
- *big*: beyond every point there is μ ≤₁ ∞ for which some p(x, μ) is defined.

Terms, for a number n: Ω₀, …, Ωₙ; ϑᵢ(b) for i < n, where b may contain Ω_{i+1}; and sums ω^{a₁} + … + ω^{a_k} on the top level n only. Order: Ωᵢ ≤ everything of level i < Ω_{i+1}; and ϑᵢ(a) < ϑᵢ(b) if a < b and all parameters of a of level ≤ i are below ϑᵢ(b), or if ϑᵢ(a) ≤ some such parameter of b.

> **Theorem** (`tower`). Let α ≤₁ ∞. For every n the closed terms of level 0 have values below α, and a smaller term has a smaller value.

*Proof.* Let Ω₁ = α < Ω₂ < … < Ωₙ be points ≤₁ ∞. A point z *represents* ϑᵢ(b) if Ωᵢ < z and there are x < μ, z < μ with z ≤₁ p(x, μ), where x represents b with z in the place of Ω_{i+1}; the witnesses lie below Ω_{i+1}. Only such finite facts are used, never that a value is least. So the whole configuration can be copied.
(1) If z represents ϑᵢ(b) and resembles a later point, a smaller z′ > Ωᵢ represents it with all witnesses below z (`descend`). (2) If a < b and x represents b, some x′ < x represents a (`lower`, induction on the order of the terms). For ϑᵢ(a) < ϑᵢ(b) by the first rule: the parameters of a get values below z by induction; so a gets a value x′ < x with z in the place of Ω_{i+1}; then p(x′, μ) < p(x, μ), so z resembles a point beyond p(x′, μ), and (1) applies. (3) Every term has a representative, by (1) from Ω_{i+1} down. Take least representatives. ∎

*Weak growth.* In (2) one needs p(x′, μ) < p(x, μ) although p grows only weakly. Each representative z is asked to resemble a point beyond which a new value of p has been seen: z < ξ, p(z, ν) < p(ξ, ν). Copying this below z, above any x < z, shows that p is *new* at z: p(x, y) < p(z, y) for all x < z (`vis_new`). So resemblance itself chooses arguments at which p grows strictly.

`tower_strict` is the case of strict growth, `add_weak` checks the hypotheses for y + h(x).

> **Corollary** [hand]. The place is at least the ordinal of Π¹₁-CA₀.

*Proof.* Take the usual notations with 0, +, Ω₁, …, Ωₙ and ϑᵢ, i < n (Wilken, arXiv 1710.01870, section 1; their countable parts for all n together have this ordinal). Sums are allowed on every level there, but in our terms only on the top. Translate: [0] = Ω₀, [Ωᵢ] = Ωᵢ, and for ξ of level i < n
[ϑᵢ(a)] = ϑᵢ([Ω_{i+1}·2 + a]), and [ξ₁ + … + ξ_k] = ϑᵢ([Ω_{i+1} + ξ₁ + … + ξ_k]) for k ≥ 2. (For i ≥ 1 Wilken's ϑᵢ(0) is Ωᵢ.)
A sum is thus lifted level by level to the top, where it is the formal sum of the ω^{[ξⱼ]}. The recursion ends: after at most n steps only shorter notations are left. The order is respected, by induction on the length: Ω_{i+1} + ξ < Ω_{i+1}·2 + a, both codes are monotone, and lifting adds no parameters of level ≤ i. For a sum c: c < ϑᵢ(a) iff all summands are below ϑᵢ(a), and ϑᵢ(a) ≤ c iff it is ≤ the first summand. ∎

So the exponentials of the second climb and all sums that the notations need are made by ≤₁. This is stronger than NOTE-2, section 2, which this corollary replaces.

## 3. Outpost 10: is the place the same as for full addition?

- **Not lower** [Lean + hand], by section 2.
- **Which part of addition is needed to have all of it** [hand]. Let p′(x, y) = y + x for y = ω^ρ and x < y·ω, instead of x < y. *Over (≤, p′) and over (0, +, the predicate "is a power of ω") the relation ≤₁ is the same.* Proof by induction: add to a finite tuple 0, all summands and all end sums of Cantor normal forms; these are smaller, so they stay below β, or below α for parameters. On such a closed tuple a power of ω is a y with p′(0, y) = y, and each further point is y + tail = p′(tail, y). So a copy for p′ respects normal forms, and with them addition; and conversely. ∎ The place for (0, +) alone is the ordinal of Π¹₁-CA₀ [literature]; that the added predicate changes nothing fits Wilken's remark in section 1, but I have not checked it.
- **What is lost with x < y.** The point y·2 can no longer be told from other points beyond all y + x. Example: for a power a of ω with a ≤₁ a·2, the restricted relation gives a ≤₁ a·2 + 1 as well, since a copy of {a, a·2} may be {a′, a′ + x} with x < a′ beyond the parameters. Full addition does not give this, since it forces a′·2. So the two relations ≤₁ differ, although each lower bound is the same.
- **Not higher: open.** Fewer relations make copying easier, but ≤₁ is itself a relation that copies must respect in both directions, so there is no simple monotonicity. My attempt was to correct a copy for full addition into one for p. It stops at relations c ≤₁ d that hold for p and not for +: the first copy says nothing about them.
- **No upper bound from the hypotheses alone** [hand]. Let γ be countable, and p(x, y) = y + 1 + x for y < γ, p(x, y) = y + x for y ≥ γ. The hypotheses hold, and the picture p(0, y) = y occurs only from γ on, so the place is greater than γ.

## 4. Outpost 9: bounded h causes no jump [hand]

> **Theorem.** Let p(x, y) = y + h(x), with h weakly growing, h(x) = δ for all x ≥ c. Then the place is at most the next ε-number D after max(c, δ).

*Proof.* Let π > max(c, δ) be an infinite power of ω below D. Cut the ordinals into blocks [πζ, πζ + π). If y lies in a block, so does p(x, y). For x ≥ c the value is y + δ, whatever x is. So parameters are seen from above only through h(x) with x < c < π, and these lie in block 0, below every cut considered.
(i) *Locality.* For μ ≥ 1 and 0 < w < w′, whether πμ + w ≤₁ πμ + w′ holds does not depend on μ. This is NOTE-2, section 4(b): the relation is decided by copies shortly below πμ + w, above πμ (induction).
(ii) As there: if μ > 0 and ω^{πν + κ} divides μ, κ < π, then πμ ≤₁ π(μ + ν) + κ.
Call a point a ≥ D *long* if a ≤₁ a + ν for all ν < D. By (ii) every Dη, η ≥ 1, is long. A point Dη + w, 0 < w < D, that is not long loses its relation before Dη + D, by (i) at a distance that does not depend on η.
(iii) *Every long a is ≤₁ β, for all β ≥ a.* Induction on β; only β = β₀ + 1 needs a proof. Let q ⊂ [a, β₀] be finite. It meets segments [Dη, Dη + D) for η₁ < … < η_k. Leave the first part, in the segment of a, where it is. For j > 1 replace the start Dηⱼ by Dη₁ + πμⱼ, with the same distances inside the part, where μⱼ < D is divisible by ω^σ, σ so large that by (ii) this start resembles everything up to the end of the last part; choose μ_k first, then the others with large enough σ, and leave gaps longer than all distances at which the points of q that are not long lose their relations. By (i) the relations inside the parts are right, points that are not long lose their relations before the next part, and copies of long points are long again. By the induction hypothesis long points of q resemble all later points of q. So the new set is a copy of q in [a, a + ν) for some ν < D, with the first part fixed. Since a is long, it can be copied below a, correctly for all parameters.
So D ≤₁ ∞. ∎

For h(x) = min(x, ω) this gives at most ε₀. Here p shows infinitely many values below each cut α > ω, and shows each of the first ω parameters exactly.

**The dichotomy for y + h(x), then.** If h is unbounded, the place is at least the ordinal of Π¹₁-CA₀. If h is bounded, it is at most the next ε-number after the data of h. Order that is shown only below a fixed point acts like finitely many maps at a time; order that is shown beyond every point gives all collapses at once, however sparse the new values are.

## For the log

26 December 2026, foothills L, third climb (lane E). One relation z = p(x, y), x < y ≤ z, growing weakly with x, with new values beyond every point: every α ≤₁ ∞ has below it the closed terms of n nested collapses, for each n (`tower`) [Lean]; so α is at least the ordinal of Π¹₁-CA₀ [hand]. This holds for y + x with y = ω^ρ > x, so nothing lies strictly between Bachmann–Howard and full addition; whether the restricted addition goes higher is open. For y + h(x) with h bounded there is no jump [hand]. Orders 2 and 3, E and I not treated.
