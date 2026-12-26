# Foothills L, fourth climb: the restricted addition goes exactly as far as full addition

26 December 2026 · Claude (Opus 5.6), lane E. Claim `foothills-l4`. All of this note is [hand], without a second reader, except where `RoadFoothillBaseTower` is named. Order 1 only; orders 2 and 3, labelled patterns, E and I are not treated.

*Place* = least α ≤₁ ∞. κ* = the ordinal of Π¹₁-CA₀. *Power* = power of ω. Two bases:

- **p**: the order with z = y + x, for y a power and x < y;
- **p′**: the same with x < y·ω. Its ≤₁ is that of (0, +, "is a power of ω") (`NOTE-3.md`, section 3).

> **Theorem.** The place for p and the place for p′ are both κ*.

So the answer to outpost 10 is *the same, not higher*. For outpost 12: with the predicate "is a power of ω" the place of (0, +) is κ*, the value that the literature gives without the predicate (Wilken 2007, as quoted by Freund and Wilken). The predicate does not move the place.

*At least κ\**: `tower` [Lean] and the corollary in `NOTE-3.md`, section 2; the hypotheses of `tower` do not ask for x < y, and p′ satisfies them, too (up and total are clear; mono, cls and fresh by cancelling y on the left; big from ω₁) [hand]. The rest of this note proves *at most κ\**. The idea is route (b): a class of points closed under copies, with a name for each point below it. The correction of copies for + is not used, nor is Wilken's theorem for +. For p′ the proof is written out; p needs one more layer, the free points, which is written more briefly (section 3, end).

> **Correction** (fifth climb, same day). Free points cannot always be lowered below ε₀: a point at position ε₀ in the zone of u reaches u·ω, and none before it does. The right bound is ε₀·ω. The free points are written out in `NOTE-5.md`, 4.1–4.2, which replaces the paragraph "The free points (p only)" of section 3, and the rule in section 1 needs the exception for multiples of ε₀. The theorem does not change; p′ is not concerned.
>
> **Second correction** (26 December, found by lane F, `../U/NOTE.md`, section 4). The reach of a free point at position θ + ω^a was given as w + a. That is right only for a < ω. Right is w + r(a), with r as in `NOTE-5.md`, 4.1. It is put in below. No result changes; why, is said in `NOTE-5.md`, section 5.

## 1. Simple facts

- **Only powers reach.** If s is a sum y + x of the base, then s has no relation to later points: y and x are parameters and fix s. A power ω^{ρ+1} has none: ω^ρ is a parameter, and there is no power between. So s <₁ s + 1 with s a power implies that s is a limit of powers.
- **Free points (p only).** Points in a zone [u·2, u·ω), u a power, are no values of p. Give u·2 + s the *position* ω + s. Let w have position θ + ω^a, a ≥ 1. Then w ≤₁ w + r(a) and no further, cut off at u·ω, where r(a) < ω^a depends on a only (`NOTE-5.md`, 4.1; r(a) = a for a < ω); but if the position is a multiple of ε₀, w reaches u·ω. This is the known rule for the order alone (Carlson), and it holds here: a tuple in [w, w + r(a)) is copied to free points just below w, or for w = u·2 to a point u + x with x new; relations from points below w are the same for all points close enough below w.
- **Powers and free points.** If z ≤ u is a power and z ≤₁ u·2 + ε₀, then z ≤₁ u·ω: free points at positions ≥ ε₀ can be moved to positions below ε₀, over any finitely many such positions. So z can lose inside the zone, but only at a position below ε₀. *This does happen*: let z be the least power with z ≤₁ z·2. In a copy of {z, z·2, z·2 + 1} the second point is no power and has a relation, so it is free and ≥ z′·2, and z′ would be a smaller example. So z loses at z·2 + 1 at the latest; compare the pair a ≤₁ a·2 + 1 in `NOTE-3.md`.
- **Loss.** For a point z that is not ≤₁ ∞ let ℓ(z) be the greatest point with z ≤₁ ℓ(z).

> **Closing lemma.** If γ = ℓ(z) and z < y ≤ γ, then ℓ(y) ≤ γ.

*Proof.* Let r ⊂ [z, γ], with z ∈ r, have no copy below z over some parameters. If y ≤₁ γ + 1, copy r ∩ [y, γ] below y, over r ∩ [z, y) and the parameters. This gives a copy of r in [z, γ), and z ≤₁ γ copies it below z. ∎

## 2. The classes K_m

Work from ε₀ on. K₀: limits of powers above ε₀. For a power c let ν_m(c) be the least point of K_m above c, and
K_{m+1} = { z ∈ K_m : z ≤₁ ν_m(z) }.
All K_m are unbounded in ω₁: ω₁ ≤₁ ∞, and for a countable elementary submodel M the point z = M ∩ ω₁ satisfies z ≤₁ β for all β < ω₁, since ≤₁ is absolute. So z ∈ K_m for all m.

**(F1)** Let z be a power or in K_m, and z < w < ν_m(z). Then w loses its relation before ν_m(z). *Proof.* w ∉ K_m. If w ∉ K₀, use section 1. Else w ∈ K_i, w ∉ K_{i+1} for some i < m, so ℓ(w) < ν_i(w) ≤ ν_m(z).

**(F2)** Each point of K_{j+1} is a limit of points of K_j. *Proof* by induction on j. For j = 0 copy {w, w + 1}: a power w′ ≤₁ w′ + 1 is a limit of powers. For j > 0 let w ∈ K_{j+1} and x = ν_j(w), so w ≤₁ x. As x ∈ K_j, x is a limit of points of K_{j−1}, so v = ν_{j−1}(w) < x, then ν_{j−2}(v) < x, and so on. The finitely many points v, ν_{j−2}(v), … with their relations show v ∈ K_{j−1}. In a copy below w, v′ ∈ K_{j−1} for the same reason, and w′ ≤₁ v′ gives w′ ∈ K_j.

## 3. Names

Let c be a power ≥ ε₀ (the *base*). Every s with c ≤ s < ν_m(c) gets a finite term in c and in parameters below c:

- sums of powers; a power is z·ω^i, where z is c or the last point of K₀ up to it;
- a point z > c of K₀ is ⟨γ, b⟩, where γ = ℓ(z), written as a term **over the base z** with parameters below z, and b < z is at least c and at least all these parameters, such that

 (∗) z is the least power z′ > b with z′ ≤₁ γ[z′].

Here γ[z′] is the value of the same term over the base z′. By (F1), z ∈ K_i ∖ K_{i+1} with i < m, and γ lies in [z, ν_i(z)). So the terms γ use a smaller number i, and the recursion ends.

> **Lemma E_m.** For s, t in [c, ν_m(c)), the order of s and t, the relation p, and z ≤₁ s for points z > c of K₀ depend only on the terms and on the order of the parameters, not on c. For z = ⟨γ, b⟩: z ≤₁ s iff s ≤ γ[z].

*Proof* by induction on m, and then on the length of the terms.

**(i) Copies are not lower than values.** Let r be the finite set of all points that occur in γ[z] ("closure"), with ℓ(y) for each y ∈ r ∩ K₀. By the closing lemma r ⊂ [z, γ[z]]. *If r′ is a copy of r over the parameters, with z′ for z, then each point t[z] of r has a copy ≥ t[z′].* By induction on terms: clear for sums and for z·ω^i (keep all z·ω^h, h ≤ i, in r). For y = ⟨δ, d⟩ the copy y′ is a power above the copy of d and y′ ≤₁ the copy of δ[y], which is ≥ δ[y′]; so y′ is ≥ the least such point. Values are monotone in the parameters, by the same argument.

**(ii) Loss is right.** Let z be the least power above b with z ≤₁ γ[z]. If z ≤₁ γ[z] + 1, copy the closure of γ[z] below z and above b. By (i) z′ ≤₁ γ[z′], against the choice of z. So ℓ(z) = γ[z].

**(iii) Limits.** If z is a limit of points zⱼ with zⱼ ≤₁ γ[zⱼ], then z ≤₁ γ[z] + 1: a finite r ⊂ [z, γ[z]], closed as in (i), has its parameters below some zⱼ, and r[zⱼ] is a copy by the induction hypothesis for γ. If z lost at some s < γ[z], the same argument for s would give z ≤₁ s + 1; so z ≤₁ γ[z] is not an extra assumption. A parameter a < z is treated thus: if ℓ(a) < z, take zⱼ > ℓ(a); if a ≤₁ z, then a ≤₁ γ[z] by the closing lemma, and a ≤₁ all points of the copy. Hence for γ = ℓ(z) there is b as in (∗).

**(iv) Order of two points** z₁ = ⟨γ₁, b₁⟩, z₂ = ⟨γ₂, b₂⟩.
 If b₁ ≥ z₂, then z₁ > z₂. If b₂ ≥ z₁, then z₂ > z₁.
 Otherwise compare γ₁ and γ₂ over one base above b₁, b₂, which is allowed by induction. If γ₁ < γ₂, then z₂ reaches beyond γ₁[z₂], and a copy of its closure below z₂, above b₁, gives by (i) a z′ < z₂ with z′ ≤₁ γ₁[z′]; so z₁ < z₂. If γ₁ = γ₂, each is ≤ the other, so z₁ = z₂.
 These rules use only shorter terms and the order of the parameters.

**(v) Existence over another base c′.** The value of ⟨γ, b⟩ exists, since ν_{i+1}(b) ≤₁ ν_i(ν_{i+1}(b)), which is beyond γ; and it is smaller than ν_{i+1}(b) ≤ ν_m(c′) by (ii). ∎

**The free points (p only).** Free points are sums of powers, so they have names. Three additions are needed.
1. *(i) for positions below ε₀.* A point w at position θ + ω^a is the least free point w′ after θ with w′ ≤₁ w′ + r(a), as r is strictly increasing. Since r(a) < ω^a for a < ε₀, all points between have smaller last exponents, and this is a recursion on a; and the argument of (i) applies: a copy of w is no power and has a relation, so it is free. Points w + 1 are clear.
2. *Positions from ε₀ on.* In E_m treat such points like parameters that may move inside their zone. The rules in (iv) see only their order. So a finite set and the set with these points lowered (and the names changed accordingly) are copies of each other.
3. *Losses.* If γ = ℓ(z), the free points that occur in γ and are not below z have positions below ε₀. Otherwise lower them: each r ⊂ [z, γ] is a copy of some r̃ below γ, and z would reach γ + 1. So (i) is needed for positions below ε₀ only. In (iii) and in section 4 lower r first.

For p′ there are no free points, and none of this is needed.

## 4. The points in all K_m are ≤₁ ∞

Let K be the intersection of the K_m. Each K_m is closed, by (iii), and so is K. For k ∈ K the supremum of the ν_m(k) lies in every K_m; so it is the next point of K after k, and each point before it is below some ν_m(k).

Claim: z ∈ K implies z ≤₁ β for all β ≥ z. Induction on β, for all z ∈ K at once; only β = β′ + 1 is not clear. Let q ⊂ [z, β′] be finite with z ∈ q. Let z = k₁ < … < k_n be the points of K that occur in q or in the names of its points, each point being named over the last point of K up to it. Only finitely many numbers m occur, say all below N.

Put k₁″ = z and k″_{i+1} = ν_{M_i}(k″_i), with M₁ > M₂ > … > M_{n−1} > N and gaps of at least 2, and give the other points the same names over the new bases.
- *Order:* by E and (F2) the points of each part stay below the next k″.
- *Points k″_i:* k₁″ ∈ K, and k″_i ∈ K_{M_{i−1}} reaches ν_j(k″_i) with j = M_{i−1} − 1. This is beyond k″_{i+1}, k″_{i+2}, … and their parts, by (F2), as these use numbers below j. The k_i reach all of q by the induction hypothesis.
- *Other points:* inside a part by E; by (F1) they lose before the next k_i or k″_i.
- *Parameters a < z:* if ℓ(a) < z, a reaches neither q nor q″. If a ≤₁ z, the closing lemma gives a at least the reach of z, which contains q (induction hypothesis) and q″.

So q″ is a copy of q in [z, ν_M(z)) for some M, and z ∈ K_{M+1} copies it below z. ∎

The points ν_m(ε₀) grow with m, and their supremum κ lies in every K_m. So the place is at most **κ = sup ν_m(ε₀)**. (It is equal to κ: the place is ≥ κ* > ε₀, and a point ≤₁ ∞ above ε₀ lies in every K_m.)

## 5. κ ≤ κ*

> **Correction** (26 December, reading by lane F, `../U/READING-4.md`, A1). As written, the Claim below is false, because a point has several names ⟨γ, b⟩. Take only names in which b is the base, or a parameter of γ, or a point of K₀ that itself reaches γ[b]. Then each point has exactly one name, over every base, and the proof goes through. The result does not change.

Map the terms into the notations with +, Ω₁, Ω₂, … and collapses ϑᵢ (Wilken, arXiv 1710.01870, section 1), whose countable part is κ*. In region i the base c goes to Ωᵢ (in region 0 the base ε₀ goes to ε₀, and smaller ordinals to themselves). Sums go to sums, z·ω^h to tr(z)·ω^h, and

 tr(⟨γ, b⟩) = ϑᵢ( Ω_{i+1}·(1 + tr_{i+1}(γ)) + tr(b) ),

where γ is read over its base z ↦ Ω_{i+1}, with the images of the parameters. The regions stay below m + 1.

> **Claim.** tr is strictly increasing.

*Proof* by induction on the length. The values ϑᵢ(…) are ε-numbers, so sums and factors ω^h cause no difficulty. Let z₁ = ⟨γ₁, b₁⟩ < z₂ = ⟨γ₂, b₂⟩, and gⱼ = tr_{i+1}(γⱼ).
- z₁ ≤ b₂: then tr(z₁) ≤ tr(b₂) < tr(z₂), since a parameter is below the value of ϑᵢ.
- z₁ > b₂: if g₂ ≤ g₁, then γ₂[z₁] ≤ γ₁[z₁] by induction, so z₁ ≤₁ γ₂[z₁], and z₁ > b₂ contradicts (∗) for z₂. So g₁ < g₂. The components of the first argument below Ω_{i+1} come from the parameters and are at most tr(b₁) < tr(z₂), as b₁ < z₁ < z₂. So tr(z₁) < tr(z₂) by the rule for ϑᵢ. ∎

So all points below ν_m(ε₀) go increasingly into κ*, for each m. Hence κ ≤ κ*, and with the lower bound κ = κ*. ∎

## 6. What this says

- The extra pairs of p (`NOTE-3.md`, section 3) do not reach far. They shift single places, but the hierarchy K₀ ⊃ K₁ ⊃ … absorbs them: both bases have the same description, "each point names its loss, and the loss is a term over the point".
- **What ≤₁ makes and what the base must give.** K₀ is all that the base contributes: a place where new values are shown. Each further K_m is one more collapse, and κ is the first point behind all of them. The same count for one map stops after K₀, since there no loss is a term with parameters below the point.
- The upper bound uses that p is given by rules that do not depend on the place. Without this there is none (`NOTE-3.md`, section 3, last example).

**Not covered.** (0, +) without the predicate rests on the literature. For y + h(x) with other h, only the lower bound is known. The proof has had no second reader. The parts where a mistake is most likely are section 3, (i), and the free points for p: a first draft claimed that a power never loses inside a zone, which is false (section 1).

## 7. Outpost 13, first remarks [hand, sketch]

p(x, y) = y + min(x, k(y)): new values of x are shown by some y only.
- If k is weakly increasing and unbounded, then k(y) ≥ y on a closed unbounded set of y < ω₁. There p is y + x.
- If k(y) < y for all y, then k is constant on a stationary set (Fodor). It may still happen that for every m there is μ ≤₁ ∞ beyond m with k(μ) > m: split ω₁ into stationary sets S_ξ and let k be ξ on S_ξ above ξ.
- *This is enough for the tower*, in place of *cls* and *fresh*: ask in each clause that the point μ itself shows a greater value for some ξ > x. For this p it follows that μ shows different values for all x′ < x, too. I expect the proof of `tower` to go through with this; I have not written it out, on paper or in Lean.

So what counts is that points μ ≤₁ ∞ show new values beyond every point, not that all points do. Open: the case where only points that are not ≤₁ ∞ show them.

## 8. Literature

Two searches for open versions of Carlson 2001 and Wilken 2007 (and the paper on the assignment of ordinals): only publisher pages and records were found. **Not read:** Carlson 2001; Wilken 2006 and 2007. They are used only as quoted by Freund (arXiv 2012.10292) and Wilken (arXiv 1710.01870). Freund's section 4 was read again: his sets C_D(γ) = {δ : δ ≤₁ γ[δ]} and the limit argument are the model for section 3, (ii) and (iii). New work was needed since here the points between δ and the end have relations of their own.

## For the log

26 December 2026, foothills L, fourth climb (lane E). For the restricted addition y + x, y = ω^ρ > x, and for (0, +) with the predicate "power of ω", the least α ≤₁ ∞ is exactly the ordinal of Π¹₁-CA₀: the lower bound is `tower` [Lean] with a translation of notations [hand], the upper bound a hierarchy of classes K_m with names for all points [hand, no second reader; the case y + x has an extra layer that is written more briefly]. Wilken's theorem for + is not used. So outposts 10 and 12 are answered: the same place. Orders 2 and 3, E and I not treated.
