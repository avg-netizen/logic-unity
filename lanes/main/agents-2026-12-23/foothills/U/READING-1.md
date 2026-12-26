# Independent reading of `LEMMA-1.md`

Reader: lane C, 26 December 2026. Read: `LEMMA-1.md`, `../L/NOTE-4.md` sections 1–3, the statements in `RoadFoothillsSteady.lean`. `NOTE-5.md` to `NOTE-8.md` were not read, and lane F was not asked. Order 1 only. One reading by hand; no part of the lemma itself is in Lean except `steady`.

## Verdict

**The lemma holds, with additions.** I found no gap that I could not close in a few lines. Two places need a repair:

* **N2, last clause, is false as written**: v < w gives only η[v] ≤ η[w]. The proof needs no more than that.
* **N4, first half**: the proof in L (section 3, (iii)) does not say why the copy lies *below* w. It does; the reason is N5 (lines in A2).

The other additions make explicit what the text uses silently. I did not check the theorems that use the lemma.

## Additions

**A1 (N2).** Counterexample to "<": η = ⟨x·2, x⟩, v = ω^ω, w = ω^(ω²). The least z ∈ K above v, and the least above w, that reaches z·2 is ε₀ both times (ω^(θ + ω^c) reaches c further, and c < z below ε₀). So η[v] = η[w]. What holds is ≤: ⟨δ, d⟩[w] lies above d[w] ≥ d[v] and reaches δ[⟨δ, d⟩[w]], so it is ≥ the least such point over v; for sums it is clear. In (A), "it would reach d[w] > d[v]" becomes "≥", and that contradicts the choice of w just as well. "Also yₖ₊₁ < w" does not need N2: otherwise xₖ would reach w.

**A2 (N4).** Let w be the limit of zₖ, all reaching d[zₖ]. The copy r[zₖ] is below w because d[zₖ] < zₖ₊₁. *Proof.* Let m be the degree of d. For m = 0 there is no point of K up to d[zₖ]. For m > 0 let zₖ₊₁ ≤ d[zₖ] < ν_m(zₖ). Then zₖ₊₁ ∉ K_m, so for some i ≤ m − 1 its loss is < ν_i(zₖ₊₁) ≤ ν_{m−1}(zₖ₊₁) ≤ d[zₖ₊₁], a contradiction. ∎ Without this the argument would fail: by A1, d[zₖ] could be one and the same point for many bases.

**A3 (closed points are cofinal).** *If λ > y is a limit and no v ∈ (y, λ) reaches λ, the points closed after y are cofinal below λ.* *Proof.* Let y < b < λ, b not closed. Let v be the least point in (y, b] that reaches beyond b, and c = ℓ(v) < λ. For u ∈ (y, v), ℓ(u) ≤ b < c; for u ∈ [v, c], ℓ(u) ≤ c. So c is closed, and c > b. ∎ This is used
 - in the run: that every top is a limit of closed points, so that a point of K never follows a closed point directly;
 - in (B) and in (1): that b can be taken closed;
 - in (2): that y* exists;
 - in (3): that closed terms, not only terms, are cofinal before λ[w′].

**A4 (closedness does not depend on the base).** Used in the successor case, in (1) and in (3). A term s is closed over x iff its last top z loses at or before s[x], or there is no top. Both z and ℓ(z) are positions with terms contained in s, so N2 applies.

**A5 (last top).** In (1) the interval (y, y*] has no term, so a last top has to be shown to exist. A limit of tops after y is a top after y: a v below it that reaches it would reach an earlier top beyond v. So the tops in (y, y*] have a greatest one, if there are any.

**A6 (layers need a mark for limits).** The map of a type that begins with p depends on whether the state before is at a closed point (then m changes) or at a limit λ ∉ K (then m stays). The state (t, m) shows this if the quantifier depth is at least 2: t is empty or has a last point, or it has none. This should be said where layers are defined.

**A7 (the two cases).** "d = c + 1" must mean: c *closed* after w (or c = w). Example: if ν is the first point of K after w, then d = ν + 1 is a case d = ℓ(λ), λ = ν. The cases are complete: if d = c + 1 and v ∈ (w, c] reaches beyond c, take the least such v; it is a λ with ℓ(λ) = d. If no such v exists, c is closed.

**A8 (below ε₀).** L works over bases ≥ ε₀, U over all of K. For this base (no free points) L's section 3 uses only that K₀ is the class of limits of powers, so it goes through from ω^ω on. One sentence is missing.

## Step by step

| place | verdict |
|---|---|
| ≤₁, transitivity, limits, loss, ℓ(z) ≤ ℓ(x) | holds |
| "only K reaches", x ∈ K reaches x + 1 | holds |
| N1 | holds; say y < κ* |
| N2, terms and order of parameters; parameters with no bound below the point | holds. In (i) and (iv) each parameter is put into the finite set and stays fixed, so the copy lies above it; no bound is used |
| N2, last clause | **false as written; holds with A1** |
| N3 | holds with A8; (iii) gives the bound b, and every later b′ < z works since z is least |
| N4, first half | **holds with A2** |
| N4, second half | holds, by (i), with b and the parameters in the finite set |
| N5 | holds; the degree is the least m with s[x] < ν_m(x), and each ν_m is a term without parameters, so N2 gives independence of the base |
| the run, constant m | holds with A3; the argument with f and g is right, and the hypotheses of `steady` are met |
| layers | holds with A6 |
| T, with layers | holds. ω^(k+1) is an ω-power of ω^k also for the maps; `steady` uses only the finite monoid and the law, which the layered types have. At a limit β, ω^β is a sum of ω terms of the same type g, and g^ω = g |
| similar parameters | holds: exponents ≥ ω have type m₀ each, the rest is the same. Order among the parameters is not needed: (B) follows the term, and (A) follows from (∗). Both terms must be valid |
| (B), a top named from a closed b | holds. In a given term b is closed by definition; the replacement by N3 is only needed where a point is given without a term, see A3 |
| (B), only bare rests use parameters directly | holds: θ lies before the next point of K; all other parameters pass into η, over z |
| (A), no v reaches w | holds with A1 |
| (A), successor | holds with A4, A7 |
| (A)(1), absorption, several tops | holds with A3–A5. m_η R(t_η) · m = m since m is a right multiple of m_(η+1). The tops are taken from the right, b falls each time, so the descent ends. η < λ: otherwise η[z] ≥ d[z] by N2, and z would reach d[z] |
| (A)(2) | holds with A3 |
| (A)(3) | holds with A3, A4: a closed c′ before λ[w′] over w′ has a term with parameters < w′ (N3), is closed and before λ[w] over w (N2), hence in the list; so w′ reaches everything before λ[w′]. d[w′] follows since λ[w′] reaches it |
| (A)(4) | holds: fₖ · fₗ = fₗ makes each group equal to its last factor |
| Remark (colours) | plausible; only looked at |

## Attempts to break it

- *y = 0.* (0, ω^ω) has type m₀. With d = x + 2, y* = ω^(ω²) + 2: the last top is ω^(ω²), named from b = 2, and the absorption works.
- *Parameters just below w.* d = x·2: the cₖ are x + aₖ with aₖ cofinal in w. The sequence is needed, and (3) gives w′ = w. This is where A1 bites, and only ≤ is used.
- *Loss x·2 + x and x·ω:* both are limits outside K, λ = d; closed terms before them are x·2 + a and x·n + a. Nothing special.
- *Loss ν + 1, ν the next point of K:* the limit case, see A7.
- *A limit whose parameters grow:* λ the next point z after w that reaches z·2. The closed terms before it use a < w without a bound, also as parameters of inner points; they are positions over x and pass into η. Holds.
- *Program:* constancy of m and u · m = m for products of up to five tops, losses x + 1 to x + 12, in 4,000 random finite algebras (automata with limit steps): 0 failures. This tests only the algebra, not N1–N5.
