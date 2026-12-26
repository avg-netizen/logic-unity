# Region U, fourteenth climb: "order and resemblance do not show strength" – what is Lean, what is by hand (lane F, 26 December 2026)

For a reader who wants to check sentence 6 of `PROGRAMME.md`. Besides this sheet only `LEMMA-1.md` and `../L/NOTE-4.md` are needed. Order 1 only. Orders 2 and 3, labelled patterns, E and I are not treated. Grades: [Lean]; [hand], without a second reader unless stated.

> **Theorem.** Let ≤₁ᶜ be resemblance over the order with the colours "remainder modulo ω^ω", and ≤₁ˢ resemblance over 0, +, "is a power of ω". Let κ* be the place of ≤₁ˢ. Then **(ε₀, <, ≤₁ᶜ) and (κ*, <, ≤₁ˢ) satisfy the same sentences with quantifiers over points and over sets.** In both structures the colours, + and ω^x are forgotten.

So no sentence in < and ≤₁, and no number of guessed sets, tells the ordinal of Π¹₁-CA₀ from ε₀.

## 1. The side of ε₀: Lean

Here s < ε₀ is arbitrary; the theorem uses s = ω.

| Statement | Lean |
|---|---|
| the rule for the reach; the place is ε₀ | `RoadFoothillsRuleMod.rule`, `RoadFoothillsPlaceMod.place` |
| the recursion: M(a + 1) is ω copies of M(a)·R(A(a)); limits; the reaches A(ω^(s+l) + a) = M(l)·R(A(l))·A(a) | `RoadFoothillsMonadicMod.iso_succ`, `iso_lim`, `iso_A` |
| types with quantifiers over sets: finitely many; sums, ω-sums and R respect them | `RoadFoothillsMonadic` |
| the types of M(a) are constant for large a; a finite check at c succeeds exactly if they are constant from c on, and it succeeds at some step of the tower | `RoadFoothillsMonadicMod.constant_M`, `cert_iff`, `exists_cert` |
| **where the check succeeds at c, each monadic sentence of depth ≤ n has the same truth value in (ε₀, <, ≤₁ᶜ) and in (ω^(s+a), <, ≤₁ᶜ), c ≤ a ≤ ε₀** | `RoadFoothillsMonadicMod.certificate`, `sentences` |
| the same with the predicate "x has colour 0" in the language | `certificate_mark`, `mark_iff` |

*Colours in the language.* With colour 0 each colour r < ω^ω can be defined: "the points from the last point of colour 0 up to x have order type r" is a first-order formula [hand, well known]. So for s = ω every sentence with finitely many colours is covered. For s > ω and colours r ≥ ω^ω it is not: these cannot be defined in this way, and M(a) would depend on the remainder at which it starts.

*Not in Lean on this side:* that the finite data can be computed (`NOTE-4.md`, section 3a). The theorem above does not need it.

## 2. The side of κ*: by hand

| | Fact | Where | Reading |
|---|---|---|---|
| H1 | names for all points and their losses (N1–N5) | `../L/NOTE-4.md`, sections 1–3, quoted in `LEMMA-1.md` | lane C looked at sections 1–3 while reading Lemma 1′; two repairs, both in `LEMMA-1.md` |
| H2 | with K₀ = K and K_{h+1} = the points z of K_h that reach the next point ν_h(z) of K_h: all ν_h(0) exist, and their supremum is the place | `../L/NOTE-4.md`, sections 2 and 4 | one, `READING-2.md`; one reason added there (R1) |
| H3 | the place is the ordinal of Π¹₁-CA₀ | `../L/NOTE-4.md`, section 5 (upper bound); `tower` [Lean], for this base `RoadFoothillsTowerSums.tower_sums` [Lean], with a translation of notations, `../L/NOTE-3.md`, section 2 (lower bound); the ordinal of the notations: literature (Wilken, arXiv 1710.01870) | one, `READING-4.md`: holds, with additions; the upper bound needs one fixed name for each point (A1 there). **Needed only for the name κ***, not for the theorem |
| H4 | Lemma 1′ with (∗) and T: types, with layers, of the intervals before and behind a point depend only on the term of its loss, and are the entries of the run | `LEMMA-1.md` | one independent reading, `READING-1.md` |
| H5 | the comparison of the two runs | section 3 below | one, `READING-3.md`: holds, with additions A1–A5 there |

From Lean one uses here, too: `RoadFoothillsSteady.steady`, and that sums, ω-sums and R respect monadic types (`mtp_gsum`, `mtp_rt`), as they are proved for all structures with two relations.

*To H2.* L starts at ε₀, here one starts at 0; as for Lemma 1′ (addition A8 of the reading) the arguments use only that K₀ is the class of limits of powers. One half is immediate: a point that reaches everything lies in every K_h, so it is ≥ every ν_h(0). The other half, that the supremum of the ν_h(0) reaches everything, is the claim in section 4 there.

## 3. The comparison (H5), written out

Both structures are the point 0, which reaches nothing else, followed by the rest. So we compare (0, κ*) and (0, ε₀). Terms and layers τ^j are as in `LEMMA-1.md`.

**The classes on the two sides.** Left K_h, ν_h as in H2. Right let K′₀ be the class of the multiples > 0 of ω^(ω+1), that is of the points that reach further than themselves; K′_{h+1} the points z of K′_h that reach the next point ν′_h(z) of K′_h. By the rule, K′_h consists of the points θ + ω^e with e ≥ ω + i_h, where i₀ = 1 and i_{h+1} = ω^(ω + i_h): the reach ρ(i) of a point of index i contains a point of K′_h exactly if i ≥ ω^(ω + i_h). The i_h are cofinal in ε₀. So the ν′_h(0) = ω^(ω + i_h) are cofinal in ε₀.

*Every y′ on the right.* By `RoadFoothillsRuleMod.rel_shift` [Lean] ξ ↦ y′ + ξ keeps < and ≤₁ᶜ for ξ > 0, and the next point of K′_h after y′ is y′ + ω^(ω + i_h). So (y′, ν′_h(y′)) is a copy of M(i_h), whatever y′ is.

**The run on the right.** For a point x of index i its closed points are x + ρ(c), c ≤ i, and the state at number c is (type of (x, x + ρ(c)], type of M(c)). It starts with (∅, m₀), as M(0) is a bare ω^ω. After c comes c + 1, with M(c + 1) = (M(c)·R(A(c)))^ω and one more point. At a limit c the reach first gets its limit λ, then the whole reach of λ if λ ∈ K′₀; and M(c) has the constant value of the numbers before (`steady`, with c in the place of κ). These are the rules of the run in `LEMMA-1.md`. So the run is the same function of the types of the pieces that are passed.

> **Claim.** For all h and j: τ^j of (y, ν_h(y)) and of (y′, ν′_h(y′)) are the same, for all y < κ* and y′ < ε₀. And τ^j of the reach of ν_h(y) is that of the reach of ν′_h(y′).

*Proof* by induction on h, for all j at once.
- *h = 0, before the point.* Both intervals are bare. Their ends are ν₀(y) = ω^β on the left, β a limit, and a multiple of ω^(ω+1) on the right. So their order types are ω^β with β ≥ ω and ω^(ω+1), and by T both have the type m₀.
- *The reach.* The point z = ν_h(y) reaches everything before λ = ν_{h−1}(z), if h > 0, so λ and its reach, and no further than that, since z is the least such point (N1; a point outside K_{h−1} loses before λ, `../L/NOTE-4.md`, (F1), so "least in K" and "least in K_h" are the same). For h = 0 it reaches z + 1 and no further. The same holds on the right. So for h = 0 the reach is one point on both sides. For h > 0 it is (z, λ)·R(reach of λ), and both factors have the same types by the claim for h − 1.
- *h + 1, before the point.* ν_{h+1}(y) is the least z > y in K that reaches ℓ(λ), λ = ν_h(z). By (∗) of `LEMMA-1.md` the type of (y, z) is the entry m of the state after the run over (z, λ), where the start is (∅, m₀). This entry is given by the map "state before ↦ state after" of (z, λ), which is a part of τ^{j+1} of (z, λ) = (z, ν_h(z)). On the right the same holds, by the paragraph on the run. By the claim for h and j + 1 the two values are equal. ∎

**The end.** Put y₀ = 0, z_h = ν_h(y_h), y_{h+1} = ℓ(z_h). All y_h are closed after 0, so no point up to y_h reaches beyond y_h. As z_h ≥ ν_h(0), the z_h are cofinal in κ* by H2; and y_h < κ*. So

 (0, κ*) = Σ_h (y_h, z_h) · R(reach of z_h), and in the same way (0, ε₀) = Σ_h (y′_h, z′_h) · R(reach of z′_h).

Both are ω-sums, and by the claim the h-th pieces have the same type for each h. Sums respect types piece by piece (`mtp_gsum`, Lean). So the two structures have the same type of each depth. ∎

*Compared with `NOTE-6.md`, section 2:* the end there used that both sides become constant with the same value. This is not needed. It is enough that the pieces agree one by one.

## 4. Where a mistake would hurt most

1. **H2**, the claim in `../L/NOTE-4.md`, section 4, that a point in all K_h reaches everything. If the place were smaller than the supremum of the ν_h(0), the theorem would hold for that supremum and not for κ*.
2. **(∗) in `LEMMA-1.md`**, used at every step h + 1. It has been read once.
3. **The run on the right at limits λ in K′₀.** In both structures a point of K or K′₀ never follows a closed point directly, so the map of a piece R(V) is only used at limits. On the right this holds because such a point has index ≥ 1, so it is a limit of closed points.
4. The bases: over sums ≤₁ is taken with "power of ω" in the base. For 0, + alone the place is in the literature, but the names are not written out here.

## 5. What would put the rest in Lean

[estimate, not started] H5 is short once H1, H2 and H4 are there. H4 needs terms and the names N1–N5 as a Lean type; this is the large part. A detour that needs no names: isomorphisms as in `iso_succ` do not exist over sums, as pieces over different bases have different lengths; so the types have to be compared directly, by the back-and-forth of `RoadFoothillsMonadic`. I do not know whether this can be done without the terms.

## For the log

26 December 2026, foothills U, fourteenth climb (lane F). **The finite check for ≤₁ over the order with colours modulo ω^s, s < ε₀, for sentences with quantifiers over sets, is in Lean** (`RoadFoothillsMonadicMod.certificate`, `certificate_mark` with the colour 0 kept). With it the ε₀ side of "order and resemblance do not show strength" has nothing left by hand. The κ* side rests on names and classes of region L [hand], on Lemma 1′ [hand, read once], and on the comparison of section 3 [hand]. Orders 2 and 3, labelled patterns, E and I not treated.
