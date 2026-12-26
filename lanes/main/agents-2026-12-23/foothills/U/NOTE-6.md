# Region U, seventh climb: one recursion, several starts (lane F, 26 December 2026)

Order 1 only. Orders 2 and 3, labelled patterns, E and I are not treated. Grades: [hand], without a second reader; [sketch]; [computed]; [Lean]. κ* = the ordinal of Π¹₁-CA₀, BH = the Bachmann–Howard ordinal, ε⁺(σ) = the least ε-number > σ. *Place* = the least point that reaches everything.

**Answer.** The sentence "one start leads to ε₀, the other to κ*" in `NOTE-5.md` was wrong. The recursion with a *fixed* bare stretch ω^ω ends at ε₀, too. What leads to κ* is not the stretch but its **growth**: over sums the stretch behind x is as long as x, and so is the stretch behind each later point in the reach of x. The recursion on types forgets this. So we get:

> **Theorem 1** [hand; the side of the sums rests on Lemma 1′ of `NOTE-5.md`]. Give each ordinal the colour "remainder modulo ω^ω", and let ≤₁ be resemblance over the order with these colours. Its place is ε₀. **(ε₀, <, ≤₁ over colours) and (κ*, <, ≤₁ over sums) satisfy the same monadic sentences.**

Order and resemblance alone cannot tell the strength Π¹₁-CA₀ from ε₀, not even with quantifiers over sets.

## 1. The recursion with a fixed start

Let S be a countable structure (order and a forest relation). *Candidates* are the points x that are followed by a copy of S; behind S comes the next candidate. All points of S are fixed by x and their colour; points of S may reach each other, but not beyond S (for bare S colours do this; for S with its own reaches one marks only the candidates). Let σ be the order type of "x, then S", and τ the order type of its closed points (y is closed after x if no point between x and y reaches beyond y; x itself counts as number 0). The candidate with number ν is σ·ν.

- *Losses:* the closed points after x, in their order.
- *Rule:* **the candidate with number θ + ω^i loses exactly at the i-th closed point after it.**
- *M(i)*: the interval from a closed point to the next candidate of index ≥ i. M(i + 1) = (M(i) · R(T(i)))^ω, M(limit) = the sum of M(iₖ) · R(T(iₖ)) with iₖ → i. T(i) is the structure up to the i-th closed point.
- *End:* the first i with as many losses as candidates before it.

For S empty this is the order alone: ρ(i) is the i-th closed point.

> **Theorem 2** [hand; for S = ∅ the rule is Lean, `RoadFoothillsRule.rule`; for S with its own reaches sketch]. The end is e(S) = σ · ε⁺(τ).

*Proof.* The rule is proved as in `RoadFoothillsRule`. *Upwards:* the piece of x up to its d-th closed point, d < i, is moved to a candidate x′ of index d shortly below x. The shift goes by a multiple of σ, so it keeps colours. If a loss is not the next after such a piece, it lies in the reach of a candidate of smaller index, and one uses transitivity. *Downwards:* a finite set shows the index: a fixed point of S is shown by its colour over x, a candidate by its own finite set. *End:* a candidate of index i has number at least ω^i, and there are τ closed points or fewer to each candidate. If i < ω^i, the i-th closed point comes before a copy of the past of x is complete, and x loses there. If i = ω^i and i > τ, then i closed points after x contain a copy of all that comes before x, with candidates of each index < i; so x reaches everything. ∎

| Start S | σ, τ | End |
|---|---|---|
| nothing | 1, 1 | ε₀ |
| one point, n points, ω, ω^ω, any bare or structured S with σ < ε₀ | | ε₀ |
| the structure (0, ε₀) of the order alone | ε₀, ε₀ | ε₁ |
| one point that reaches a bare ε₀ + 1 behind it | ε₀ + 1, 2 | ε₀·ε₀ |
| bare σ, σ ≥ ε₀ | σ, σ | ε⁺(σ), for σ additive |

So **no fixed start ever gives a collapse.** This agrees with `../L/NOTE-3.md`, section 4: y + h(x) with h bounded.

*Check against known places.* First chains of 2 and 3 points: ω and ω^ω for the order alone; ω^ω and φ(ω^ω, 0) over sums (`NOTE-3.md`); for the colours of Theorem 1 the first chain of 2 points begins at ω^(ω+1).

## 2. Proof of Theorem 1

> A fuller text with a list of what is Lean and what is by hand is `NOTE-11.md`; there the last step is simpler.

*Colours.* Put σ = ω^ω. A point σ·ν + a with 0 < a < σ reaches nothing: over the parameter σ·ν no smaller point has its colour. Let y be any closed point and ξ > 0. The map ξ ↦ y + ξ keeps < and ≤₁, since a + σ = σ and so the candidates behind y are where they are behind 0. So Lemma 1 holds literally, and M starts with (y, next candidate), a bare ω^ω. By Theorem 2 the place is ω^ω·ε₀ = ε₀. *Sums.* By `NOTE-5.md`, section 2, the types there follow the same recursion with a start of the same type. For each depth n both recursions run through the same types, class by class (X₀ = the stretch, X_{h+1} = M after a run through X_h). They become constant with the same value p. The classes X_h are cofinal in ε₀ on one side and in κ* on the other. So (0, ε₀) and (0, κ*) both have type p. ∎

The classes correspond, but not their ordinals: the first chain of h + 1 points begins at a tower of about h letters ω on one side, and after h − 1 collapses on the other.

## 3. What the recursion forgets: how long the stretch is

A start is really a **law**: a stretch S(x) for each candidate x. A law is *natural* if S(x) is the limit of copies of S(a), a < x; so each position in S(x) has a name with finitely many parameters < x. Over sums it is x + a, a < x. Then a loss of x is a term γ[x; a], and "the first x with loss γ" is a collapse. For x′ in the reach of x the question comes again: is the stretch behind x′ measured by x′ or by something fixed before?

| Law | Losses over x | Place | Where |
|---|---|---|---|
| fixed: S(x) = σ | ε⁺(σ), the same for all x | σ·ε⁺(τ) | section 1 |
| *outer*: S(x) grows with x, but behind x′ in the reach of x new positions are only those already named below x | the fixed recursion run over x, with start of length x: ε⁺(x) | ϑ(ε_{Ω+1}) = BH | rule M, `../L/NOTE-7.md` |
| outer for n nested points | run n times | ϑ₀ϑ₁…, n collapses | rules with n − 1 classes, `../T/NOTE.md` [sketch there] |
| *own*: always measured by x′ | again a recursion of the same kind, over x | κ* | sums, `../L/NOTE-4.md` |

One step from a row to the next [sketch, from the notes named]: if the recursion over a point x ends after U(x) losses, the law that lets this x vary has the place ϑ₀(U(Ω)). With U(x) = ε⁺(x) this is Bachmann–Howard; repeated n times it is n collapses; κ* is the supremum.

**So your condition splits into two.** (1) *Bare points are named by parameters below x, unboundedly many as x grows.* This gives the first collapse and no more: `label_rule` in region T [Lean] for the lower bound. (2) *The stretch behind a later x′ has positions named by parameters ≥ x, and finitely many points can show that they are ≥ x.* This is the *tie* of regions L and T, and each level of it gives one more collapse. With neither, the end is an ε-number (times σ).

**Does e(S) take few values?** For fixed starts all σ·ε⁺(τ). For the laws of length x (bare or with countable additions): ε₀, BH, n collapses, κ*. For faster laws other values are possible; `../T/NOTE.md` has ϑ(ε_{Ω+2}).

## 4. Which base gives which law

| Base | Law | Fits? |
|---|---|---|
| order alone | S = ∅ | exactly [Lean] |
| finitely many colours by remainder; colours modulo σ; y + h(x), h bounded, on multiples of a large σ | fixed | yes |
| sums with "power of ω" | own, S(x) bare of length x·ω^ω up to the next limit of powers | up to types (Lemma 1′) |
| rule M | outer; the stretch is a bare part of the length of the labels, then a free zone with the relation of the order alone | for the count yes: `../L/NOTE-7.md`, 3.3 is exactly the fixed recursion with start Ω + δ. **For the types not as it stands:** points of the free zone at multiples of ε₀ reach the next candidate, so S is not closed. One needs T and M with a mark "reaches the end" |
| one map x ↦ ω^x | none of these | the blocks between ε-numbers grow, but nothing in them is a new loss (`../L/NOTE-7.md`, section 1: blocks of one type τ) |

## 5. Lemma 1′ at limits, for a general law

*The step.* Let γ be a loss of x with the cofinality of x: γ[x] = sup of γ_a[x], a < x. Choose a₀ < a₁ < … → x, and xₖ = the first candidate > max(yₖ, aₖ) with loss γ_{aₖ}, y₀ = y, yₖ₊₁ = γ_{aₖ}[xₖ]. Then x = sup xₖ, and

 (y, x) = Σₖ (yₖ, xₖ) · R((xₖ, γ_{aₖ}[xₖ]]).

By induction (yₖ, xₖ) has the type M(γ_{aₖ}), whatever yₖ is. For the reach one needs that (xₖ, γ_{aₖ}[xₖ]] has the type of (x, γ_{aₖ}[x]]. Then the sum is the limit of M in the recursion over x; and by `steady` the limit does not depend on the choice of the aₖ.

*What is used of the law.*
1. **Natural**: positions of S(xₖ) are positions of S(x) by the same names. Otherwise γ_a[x] and γ_a[xₖ] are not the same loss.
2. **Constant type**: for each depth n the type of S(x), and of its part up to the position a, is the same for all large x with the same type of a. For bare S(x) of length x·ω^ω this holds: the type of a bare order depends only on the part below ω^ω of a and on whether there is more.
3. **Additive**: what remains of S(x) behind one of its closed points has the type of S(x). Otherwise M depends on y.

For sums all three hold, and I found no gap in the step. This is a second look by the same person, not a second reader.

> **Correction** (eighth climb). There was a gap: if aₖ > yₖ, the interval (yₖ, xₖ) is not of the form (y, ⟨γ, y⟩), and by induction one gets its type only after an absorption step. A second one: runs over two bases must be compared as runs, not only by their types. Both are closed in `LEMMA-1.md`, a complete text of statement and proof, which replaces this section for sums. The statement and the theorems stay.

*If 3 fails*, for example S = one point: behind x the next candidate comes after one point, behind x + 1 at once. So Lemma 1′ is false as stated. The damage is harmless: M gets a different first piece, and all later pieces are as before.

*If 1 fails, the recursion itself fails.* Example [hand]: colours show for each candidate one further point if the exponent i of its number θ + ω^i is even, and two if it is odd. Let i = 3. To reach the third closed point, x would have to copy {x, x + 1, x + 2} with x ≤₁ x + 2. The copy would be a candidate with two further points, so of odd exponent, below x, that reaches its own second point. Those of exponent 1 reach only the first. So x loses at x + 2, although it is a limit of candidates with exponent 2: "a limit of points with loss γ reaches one further" is false, because γ is not the same position for them.

## 6. What could be wrong

Theorem 1 stands or falls with Lemma 1′ and lane E's names on the side of the sums. The side of the colours is in Lean for first-order sentences (eighth climb, `NOTE-7.md`, section 1). Theorem 2 for S with own reaches and the step between the rows of section 3 are sketches. The table for rule M rests on its lowering of labels.

## 7. Next

0. *Done in the eighth climb:* point 1 for σ = ω^s, s < ε₀ (`RoadFoothillsRuleMod`, `-PlaceMod`, `-TowerMod`), and point 2; see `NOTE-7.md`.
1. **Theorem 2 for bare additive σ in Lean** (near): `RoadFoothillsRule` with "multiple of σ" in place of "point"; then the colour side of Theorem 1 is as solid as the order alone.
2. **What must be added to < and ≤₁ to see a collapse?** (middle). By Theorem 1 no sentence does. One candidate is to show a parameter: the relation "a names the position y behind x", that is y = x + a, for y in the reach of x only. This is close to the comparison that gives arithmetic.
3. **Marks at the end** (middle): the recursion for rule M, and whether (BH, <, ≤₁ over M) is again equivalent to a structure of type ε₀ or ε₁.

## 8. Program

`scratch/sums_run.py n H K start` with start = `alone`, `sums`, `w1`, `w2`, …, `eps`. At depth 2 the starts ω, ω², ω³ and ω^ω all run through the same three types of M and have the certificate from class 2 on. The start (0, ε₀) of the order alone has one type from the beginning. The program works with types; it shows no lengths, and this is the point of the note.

## For the log

26 December 2026, foothills U, seventh climb (lane F). **(κ*, <, ≤₁ over sums) and (ε₀, <, ≤₁ over the order with colours modulo ω^ω) have the same monadic theory** [hand, on Lemma 1′]. The recursion of `NOTE-5.md` with a fixed start S ends at σ·ε⁺(τ), never at a collapse [hand; S = ∅ Lean]; the sentence in `NOTE-5.md` that the start ω^ω leads to κ* is corrected. κ* comes from the growth of the stretch with the point: fixed, outer (Bachmann–Howard), n levels, own (κ*). Lemma 1′ needs a natural law; an example shows that the recursion fails without. Orders 2 and 3, labelled patterns, E and I not treated.
