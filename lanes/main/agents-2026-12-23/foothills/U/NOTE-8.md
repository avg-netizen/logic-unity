# Region U, ninth climb: what does and what does not count collapses (lane F, 26 December 2026)

Order 1 only. Orders 2 and 3, labelled patterns, E and I are not treated. Grades: [Lean]; [hand], without a second reader; [sketch]. κ* = the ordinal of Π¹₁-CA₀, BH = the Bachmann–Howard ordinal. *Place* = the least point that reaches everything. ℓ(x) = the greatest point that x reaches. D(x): x reaches x·2. Rules p, M, M_D as in `../L/NOTE-4.md`, `../L/NOTE-7.md`, `../T/NOTE.md`.

**Answer.** The sketch in `NOTE-7.md`, section 2, is **wrong**. Chains of D-points do not count collapses. They tell only "none" from "at least one": wherever D occurs because of a collapse, chains of every finite length occur. Rule M is the counterexample to "h = 1 but not h = 2". More than that: no monadic sentence in <, ≤₁ and D separates M from p [hand, conditional, section 3]. What counts for the bases in the table is another relation, "x loses at a label that is itself a later point" (section 4).

> **Limit of this note** (tenth climb). T and D measure strength only for the bases in the table. `NOTE-9.md` has a rule with place ≤ ε₁ for which both occur, and one with place BH for which T occurs.

| | place | longest chain of D-points | longest chain of T, in steps (section 4) |
|---|---|---|---|
| fixed bare stretch | ε-number | 0 [Lean for ω^s, s < ε₀] | 0 |
| M | BH | no bound | 0 |
| M_D, D with long blocks | two collapses | no bound | 1 |
| n − 1 nested classes | n collapses | no bound | n − 1 [sketch] |
| sums; y + x | κ* | no bound [Lean for sums] | no bound |

## 1. Why every length occurs

> **`ends`** [Lean, `RoadFoothillsChains`]. Take any base with one ternary relation P in which points that reach everything occur beyond every point. Let E(x, w) be a relation that copies keep, "w is the end of the stretch behind x", and let every point that reaches everything have an end w. Then below the place, beyond each point, there are ≤₁-chains of each finite length in which every member reaches its own end.

*Proof.* Take n points that reach everything, with their ends, and copy this finite set below the first one. ∎

So as soon as finitely many points can show the end of the stretch, there is no longest chain. `double_chains` [Lean]: over sums, E is x + x = w.

> **Theorem 1** [hand]. For M, for M_D and for the rules with n classes there are chains of D-points of every length below the place.

*Proof.* Here copies do not keep x·2, but less is enough: D(x) holds as soon as x reaches some point ≥ x·2. Let κ₁ < … < κₙ reach everything. Copy the points κᵢ, wᵢ = κᵢ·2 + ω and wᵢ + 1. The point wᵢ is a free point; it is no power and reaches wᵢ + 1. The copies κᵢ′ are limits of powers, since they reach further. For such κ′ all κ′ + r with r < κ′ are values, seen with a code below κ′ (for M_D: a code of sort 0 if there is a point of D between r and κ′, else one of sort 1); so they are fixed and reach nothing. So wᵢ′, which is > κᵢ′, is no power and reaches wᵢ′ + 1, is not among them. If it lies in the block of κᵢ′ it is ≥ κᵢ′·2, and in a later block this is clear. So κᵢ′ reaches a point ≥ κᵢ′·2. ∎

*Which comparison is right for M?* Both natural ones give the same answer. With "x reaches the end of its block" and marks at the ends, this is `full_iff` of region T [Lean]: a power reaches everything iff it is a limit of chains of every finite length, where each power reaches the end of its own block and of all later ones in the chain.

*Where the sketch went wrong.* I had said: within the reach of x the recursion for M has a fixed stretch. That is true for the *labels at which x can lose*: they are < x. But a later point x₂ in the reach of x has its own labels, up to x₂, and loses at a label only if that label is < x₂, not < x. So x₂ can reach x₂·2. Lowering says that x cannot stop among the labels ≥ x of x₂; it does not say that they are absent.

## 2. Where the chains begin over sums

| length | first chain of D-points begins at | grade |
|---|---|---|
| 1 | ε₀ | hand |
| 2 | BH = ϑ₀(ε_{Ω+1}) | hand |
| h ≥ 2 | ϑ₀ϑ₁…ϑ_{h−2}(ε_{Ω_{h−1}+1}), h − 1 collapses | sketch |
| all | supremum κ* | hand |

*h = 1.* A power z reaches z + r for all r < z iff z is an ε-number (`../L/NOTE-6.md`, section 3). *h = 2.* So the next D-point after x is the next ε-number ε⁺(x), and x must reach it. Then x reaches t[x] for each term t of x below ε⁺(x), and conversely, by continuity. This says that x lies in the class C_t for each t < ε_{Ω+1}, and the least such x is ϑ(ε_{Ω+1}). The correspondence between "x reaches t[x]" and C_t is used as in `NOTE-3.md`. *h = 3:* the next first point of a chain of length 2 after x, read over x = Ω, is ϑ₁(ε_{Ω₂+1}); and so on.

So over sums the first chain with h + 1 points begins at the ordinal usually attached to h-fold inductive definitions, with ε₀ for h = 0. This counts with the *ordinals* at which chains begin. Within M chains of every length begin below BH. So lengths alone say nothing about the strength of a structure; only the place where a chain begins does, and < and ≤₁ do not show it.

## 3. One collapse and all collapses look alike, even with D

> **Theorem 2** [hand; conditional on Lemma 1′ for bases with free points, which is written out only for sums]. (BH, <, ≤₁ over M, D) and (κ*, <, ≤₁ over p, D) have the same monadic theory. Here p is y + x for y a power, x < y.

*Proof.* Both bases have the same blocks: behind a limit g of powers a bare stretch of values, then the free zone with the relation of the order alone; from position ε₀ on some of its points reach the next power, over both bases alike. For g = h·ω the stretches have length h and g; both are bare powers ω^β, β ≥ ω, so of the same type. Run through the closed points after x, as in `LEMMA-1.md`. The one difference: at a later power g the point x can lose at g + s for all s < g over p, but only for s < x over M; there x passes from g + x to the end of the labels at once. Now the run through a bare ω^β gives the same state for all β ≥ ω (statement T of `LEMMA-1.md`, for the layer above). So after s < x and after s < g the state is the same. Hence the types agree at each stage. In both cases the place is the supremum of the same classes, ν₀ < ν₁ < … (`../L/NOTE-7.md`, 3.2), and the intervals up to νₕ have the same type for each h. ∎

So the difference between one tie and none is invisible, and not only for D: it is invisible for every colour whose value depends on the state of the run. *What is seen in Theorem 1 of `NOTE-7.md` is that a label is new at all; what is not seen is whether it is tied.*

## 4. The relation that counts

> **Definition.** T(x, s): there is a power g with ℓ(x) = g + s, where s is a power, x < s < g, and s loses before g (ℓ(s) < g).

So x stops exactly at the label s, and s is a later point in its own reach. Each x has at most one such s.

> **Theorem 3** [hand, on the lowering of labels in regions L and T].
> (a) Over a fixed stretch and over M there is no T.
> (b) Over M_D with long blocks T occurs, but not T(x, s) and T(s, s′) together.
> (c) Over sums and over p there are chains x₁ T x₂ T … T x_h of every length.

*Proof.* (a) T(x, s) gives D(x) (as g > x), so x loses nowhere over a fixed stretch. For M: if g is a limit of powers, or s below the greatest power before g, then g + s is a value with label s ≥ x, and there x cannot lose (lowering, `../L/NOTE-7.md`, 3.2; for the base with marks `loss_label` [Lean]). Otherwise g = s·ω, and g + s is the first free point over g; it reaches g + s + 1, so x does, too.
(b) *Occurs:* let c be a limit of D that loses at c⁺ + c·ω (`../T/NOTE.md`, section 4), c⁺ the next point of D. Take s = c·ω and g = c⁺. *Not twice:* a power inside a block loses at labels below itself or at the end of the block, and a successor point of D reaches only its mark (3.1, 3.2 there). So T(x, s) requires that x is a limit of D, and then the label s is tied, of sort 1, shown up to s⁺ only; so g ≤ s⁺. If T(s, s′), then s is a limit of D and loses at a tied label, at s⁺ or later. That contradicts ℓ(s) < g.
(c) Put gᵢ = x_h·ω^(h−i+2). From the end: let x_h lose at g_h + x_h·ω, so T(x_h, x_h·ω). For i < h let xᵢ be the first point after some b with loss gᵢ + xᵢ₊₁, where xᵢ₊₁, …, x_h are the points after xᵢ of the kind already described. Then ℓ(xᵢ₊₁) < gᵢ, since gᵢ₊₁·2 < gᵢ; so T(xᵢ, xᵢ₊₁). The positions gᵢ + xᵢ₊₁ are values and closed after xᵢ, so such points exist (N1 of `LEMMA-1.md`). ∎

**The sentences.** Φ₁: some x > 0 has D. For h ≥ 1, Φ_{h+1}: there are x₀, …, x_h with T(x₀, x₁), …, T(x_{h−1}, x_h). For the bases in the table Φₙ is true exactly if there are at least n collapses [sketch for n ≥ 3 with classes]. More exactly, they count the *depth of the tie* of `../T/NOTE.md`, section 2. So for D the class of ε-numbers, where the place ϑ(ε_{Ω+2}) lies between one and two collapses, I expect Φ₂ to be true as well.

**What T costs.** By Theorem 2, T cannot be defined from <, ≤₁, D by any monadic formula. But it compares a point only with one place in its own reach, so far points stay incomparable. In the recursion R gets a mark: a new first point that points to one place of X. For each fixed h the sentence Φ_h then needs types of structures with one marked place, still finitely many. I expect that the monadic theory of (κ*, <, ≤₁, D, T) is decidable [sketch; the layers of `LEMMA-1.md` would have to be done for marked types].

## 5. What could be wrong

Section 1 is safe: Lean for sums and for the base with marks, a short copy argument for the others. Theorem 2 needs Lemma 1′ with free points; the free zone is cut off at the next power, so its last points are not closed, and this must be checked in the run. Theorem 3(a) and (b) are as good as the two lowering statements, which have no second reader. In 3(b) "sort 1 is shown up to the next point of D only" is by definition of the rule.

## 6. Next

1. **The run with marked types** (near): is the theory with T decidable? It is a finite computation at depth 1 and 2.
2. **T for all rules y + lab(x, y)** (middle): is the greatest length of a T-chain always the depth of the tie, and is there a rule where a T-chain of length 1 occurs and the place is still BH? This would separate "tie" from "collapse".
3. **Lemma 1′ for bases with free points** (near), for Theorem 2.

## For the log

26 December 2026, foothills U, ninth climb (lane F). **Chains of points that reach their double do not count collapses** (correction of a sketch in `NOTE-7.md`): over every base where copies keep the end of the stretch, chains of every finite length lie below the place [Lean, `ends`; sums: `double_chains`]; the same for rule M and its variants with classes [hand]. Over a bare fixed stretch there are none below the place [Lean, `no_double`]. Over sums the first chain with 2 points begins at the Bachmann–Howard ordinal [hand], the one with h points after h − 1 collapses [sketch]. Rule M (one collapse) and y + x (all) have the same monadic theory even with this colour [hand, conditional]. A relation that counts: "x loses at a label that is a later power in its own reach": chain lengths 0 for M, 1 for the rule with two collapses, all for sums [hand, on the lowering of labels]. Orders 2 and 3, labelled patterns, E and I not treated.
