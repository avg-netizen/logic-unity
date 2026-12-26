# Lemma 1′, self-contained (region U, lane F, 26 December 2026)

For a second reader. No other note is needed, except to check the facts N1–N5. Order 1 only. Grade: [hand], one independent reading (lane C, `READING-1.md`, 26 December 2026): the lemma holds, with additions. **Lane C found that the last clause of N2 was false as written ("<" for "≤"), and that the proof of N4 lacked a reason; both are repaired here,** and the additions A3 to A8 of the reading are put in at their places. This text replaces the proofs in `NOTE-5.md`, section 2, and `NOTE-6.md`, section 5; those had two gaps (see the end).

## Definitions

**≤₁.** The base is the class of ordinals with 0, + and "is a power of ω". x ≤₁ y, for x ≤ y, means: every finite set Z below y has a copy below x that fixes the points of Z below x. A *copy* keeps 0, order, sums, "power of ω" and ≤₁, in both directions. We say *x reaches y*. If x ≤₁ y ≤₁ z then x ≤₁ z; if x ≤₁ z and x ≤ y ≤ z then x ≤₁ y; and x reaches a limit if it reaches all points before it. κ* is the least point that reaches everything. For x < κ* the *loss* ℓ(x) is the greatest point that x reaches. So ℓ(z) ≤ ℓ(x) for x < z ≤ ℓ(x).

**K** is the class of limits of powers of ω. A point outside K reaches only itself, and x ∈ K reaches x + 1.

**Closed.** c ≥ y is *closed after y* if no v with y < v ≤ c reaches beyond c. A *top* after y is a point z ∈ K, z > y, that no v ∈ (y, z) reaches.

- *Closed points are cofinal.* If λ > y is a limit that no v ∈ (y, λ) reaches, the points closed after y are cofinal below λ. For let y < b < λ, b not closed, v the least point in (y, b] that reaches beyond b, and c = ℓ(v) < λ. Points u ∈ (y, v) have ℓ(u) ≤ b < c, points u ∈ [v, c] have ℓ(u) ≤ c. So c > b is closed. This is used for tops in the run, in (B), in (1), for y* in (2), and in (3).
- *A last top exists.* A limit of tops after y is a top after y: a v below it that reaches it would reach a top beyond v. So the tops in an interval (y, y*] have a greatest one, if there are any.
- *Closedness does not depend on the base.* A term s is closed over x iff the last top z loses at or before s[x], or there is no top. Both z and ℓ(z) have terms contained in s, so N2 below applies.

**Terms.** A term s names a position s[x] > x over a base x ∈ K; it may contain parameters < x. (a) If c is x or a closed term, c + θ is a term, where θ < the next point of K is a sum of powers ≥ x and a parameter. (b) If b is x or a closed term, ⟨η, b⟩ is the least z ∈ K with z > b that reaches η[z]; here η is a term over z with parameters ≤ b. (c) Then s[z] is a term over x for each term s with s[z] ≤ η[z].

**Similar** parameters: a = ω^β₁ + … + ω^βₖ + n and ã = ω^β̃₁ + … + ω^β̃ₖ + n with all β, β̃ ≥ ω, the same k, and the same n < ω^ω.

**Facts used** (`../L/NOTE-4.md`, sections 1–3; below ε₀ the known rule: ω^(θ + ω^c) reaches c further). L works over bases ≥ ε₀. Here there are no free points, and then its section 3 uses of K₀ only that it is the class of limits of powers; so it holds from ω^ω on. Always y < κ*.

- **N1.** For a term η with parameters ≤ y the point ⟨η, y⟩ exists, is < κ*, and its loss is exactly η[⟨η, y⟩].
- **N2.** Order and ≤₁ between positions depend only on their terms and the order of the parameters, not on the base; and v < w gives η[v] ≤ η[w]. (Not "<": for η = ⟨x·2, x⟩, v = ω^ω, w = ω^(ω²) both values are ε₀. *Proof of ≤:* for sums clear; ⟨δ, d⟩[w] lies above d[w] ≥ d[v] and reaches δ of itself, so it is at least the least such point over v.)
- **N3.** Every z ∈ K, z < κ*, is ⟨η, b⟩ for some b < z, and then for each b′ with b ≤ b′ < z. Every position over x has a term.
- **N4.** If w is a limit of points zₖ that reach d[zₖ], then w reaches d[w] + 1. If w reaches d[w] + 1, then for every b < w some v ∈ (b, w) reaches d[v].
  *Added to the proof in L, 3 (iii): why the copy r[zₖ] lies below w.* Because d[zₖ] < zₖ₊₁. Let m be the degree of d (N5), ν_j(z) the next point of the class K_j of L after z. For m = 0 there is no point of K up to d[zₖ]. For m > 0 suppose zₖ₊₁ ≤ d[zₖ] < ν_m(zₖ). Then zₖ₊₁ ∉ K_m, so for some i ≤ m − 1 its loss is < ν_i(zₖ₊₁) ≤ ν_{m−1}(zₖ₊₁) ≤ d[zₖ₊₁], but it reaches d[zₖ₊₁]. Contradiction.
- **N5.** Each position s over x has a *degree* < ω. It is 0 if there is no point of K in (x, s[x]]. For z ∈ K in (x, s[x]] the degree of ℓ(z) over z is smaller than that of s over x. It depends on the term only.

**Types.** For an interval I let τ⁰(I) be the monadic type of (I, <, ≤₁), for a fixed quantifier depth. R(X) is X with a new first point that reaches all of X; p = R(∅). If no point of I reaches into J, the type of I ∪ J is the product. Types form a finite monoid with a power x^ω and with R, and (xy)^ω = x(yx)^ω.

**The run.** Let x ∈ K and go through the closed points after x. After c comes c + 1; if λ is a limit of closed points, the next one is ℓ(λ) (λ itself if λ ∉ K), since a point that reaches everything before λ reaches λ, and so ℓ(λ). A *state* is a pair (t, m). Start: t = ∅, m = m₀, the type of a bare ω^ω.

- After c comes c + 1: m becomes (m · R(t))^ω, and t becomes t · p.
- At a limit λ: m keeps its constant value, and t becomes t · (type of [λ, ℓ(λ)]).

*m is constant before every limit* (`steady`, Lean). New values of m are right multiples of old ones, so from some c° on all m generate the same right ideal. Let e, e⁺ = (e·r)^ω and d, d⁺ = (d·q)^ω be two such values with their successors. From e = e⁺z follows e·r·e = e, and so d·q·d = d. Hence f = e·r and g = d·q satisfy f·g = g, g·f = f, and f^ω = (g f)^ω = g (f g)^ω = g·g^ω = g^ω. So all successors have the same value, and with them all limits. ∎

**Layers.** τ^(j+1)(X) consists of τ^j(X) and the map "state before X ↦ state after X" for τ^j. It is again a finite monoid with ^ω and R and the same law: maps are composed; the quantifier depth is at least 2, so that t shows whether the state is at a closed point (t is empty or has a last point; then m changes at a first point p) or at a limit λ ∉ K (then m stays); for R(V) the map depends only on τ^j(V); for X^ω one repeats the map of X until m is constant.

**T.** *For each j the type τ^j of a bare ω^β is the same for all β ≥ ω*, namely m₀. For τ^j(ω^(k+1)) = τ^j(ω^k)^ω, so `steady` with r = 1 gives a constant value from some k < ω on, and it stays by induction on β. So similar bare orders have the same τ^j.

## Statement

> **Lemma 1′.** For all j:
> (A) for a point y and a term d with parameters ≤ y, τ^j of the open interval (y, ⟨d, y⟩) depends only on the term d and on its parameters up to similarity, not on y;
> (B) for a term s over x, τ^j((x, s[x]]) depends only on the term s and on its parameters up to similarity, not on x.
>
> (∗) The value in (A) is the entry m of the state after the run through (w, d[w]], w = ⟨d, y⟩.

## Proof

By induction on the degree i of d and s, for all j at once.

**(B), from (A) and (B) for smaller degrees.** Induction on the term. If there is no point of K in (x, s[x]], the interval is bare: use T. Otherwise let z be the last top after x up to s[x]. It is ⟨η, b⟩ with b closed after x (by N3 one may replace b by the end of the last top's reach, if this is later). So
 (x, s[x]] = (x, b] · (b, z) · R((z, s′]) · (bare rest), where s′ is s[x] or ℓ(z), whichever is less.
The first factor has a shorter term. For the second use (A), for the third (B); both have smaller degree by N5. The parameters of η lie below z: they are parameters < x or positions over x, and positions with the same term over two bases are similar. For the last factor use T. ∎

**(A) from (B) of the same degree.** We show (∗); then (A) for j follows from (B) for j + 1. Induction on w = ⟨d, y⟩, for all y and d of degree ≤ i. No v ∈ (y, w) reaches w: it would reach d[w] ≥ d[v], against the choice of w. The cases below are complete: let d = c + 1. If c is closed after w, or c = w, it is the first case. If not, the least v ∈ (w, c] that reaches beyond c is a limit λ with ℓ(λ) = d, the second case. If d = w + 1, the interval is bare up to the next point of K, of type m₀, and m₀ = (m₀·p)^ω.

*Successor, d = c + 1 with c closed after w.* Put y₀ = y, xₖ = ⟨c, yₖ⟩, yₖ₊₁ = ℓ(xₖ) = c[xₖ]. By N4 the supremum reaches c + 1, and if yₖ < w then xₖ < w; also yₖ₊₁ < w, for otherwise xₖ would reach w. So w = sup xₖ. All yₖ are closed after y. The interval is the sum of the pieces (yₖ, xₖ) · R((xₖ, c[xₖ]]). By induction (yₖ, xₖ) has the value m of the run over xₖ up to c, and by (B) for j + 1 and j this is the value over w, as is the type t of the second piece. The sum is (m · R(t))^ω. ∎

*Limit, d = ℓ(λ), λ a limit of closed points over w.* Let m be the constant value before λ, reached at c°.

(1) *Absorption: u · m = m for the type u of (y, y*], if y* < w is closed after y.* If there is no top, u is bare. Else cut (y, y*] at its last top z = ⟨η, b⟩, b closed after y or b = y: u = u′ · m_η · R(t_η) · (bare). Here m_η, t_η belong to the run over z; by (B) one may read them over w. η is a closed point before λ over w, for otherwise z would reach d[z]. A bare piece before m is absorbed, since m begins with m₀ and θ + ω^β is again a bare stretch up to the next point of K. Next, m_(η+1) = (m_η R(t_η))^ω is fixed by m_η R(t_η) from the left, and m is a right multiple of m_(η+1). So m_η R(t_η) m = m. Then go on with (y, b], which ends earlier.

(2) *A sequence.* Take a closed c₀ in [c°, λ) and a point y* < w, closed after y and ≥ its parameters; it exists, since no v in (y, w) reaches w. List all closed terms before λ with parameters < w; they are countably many. Put y₀ = y*, xₖ = ⟨cₖ, yₖ⟩, yₖ₊₁ = cₖ[xₖ], where cₖ is the greatest among c₀ and those of the first k terms of the list whose parameters are ≤ yₖ. As w reaches cₖ[w] + 1, we have xₖ < w by N4, and yₖ₊₁ < w. Let w′ be the supremum.

(3) *w′ = w.* Each c of the list with parameters < w′ is ≤ cₖ for almost all k. So w′ reaches c[w′] by N4, hence everything before λ[w′], hence λ[w′] and d[w′]. As w is the least such point, w′ = w.

(4) *The product.* The interval (y*, w) is the sum of pieces of type fₖ = m · R(tₖ), by the induction on w and (B); here cₖ ≥ c°, so the first factor is always m, and tₖ = t at cₖ. By (1), fₖ · m = m, so fₖ · fₗ = fₗ. Some f occurs infinitely often. Group the pieces so that each group ends with an f: each group has the type f, and the sum is f^ω, the value at cₖ + 1, which is m. By (1) again, (y, w) has the type u · m = m. ∎

**Remark.** The same proof works with a colour of points that depends only on the term of the loss, such as "x reaches x·2": then there are two operations R, and the run changes from one to the other when it passes the position x·2.

## Where to look first

1. **N4 and N2** for terms with parameters beyond every bound below w. In `../L/NOTE-4.md` they are proved there in section 3, (i) to (iii).
2. **Step (3)**: that the terms with parameters < w′ are cofinal before λ[w′] (N3 over the base w′; closed by the additions on closed points).
3. **(B)**: that a top can always be named from a closed b, and that nothing but bare rests uses parameters directly.

## What was wrong before

- *Limits.* The older proofs took xₖ = the first point after max(yₖ, aₖ) with loss γ_{aₖ}, and said that (yₖ, xₖ) has the type of M, "whatever yₖ is". If aₖ > yₖ this is not an instance of the lemma; there is an extra piece (yₖ, yₖ′]. The absorption (1) repairs it.
- *Bases.* They compared runs over two bases by their types alone. One needs that the *run* over (x, γ[x]] does not depend on x, that is, layers.

The statement here is a little stronger than in `NOTE-5.md`: y need not be closed, similar parameters are defined, and layers are added. No theorem that uses the lemma changes.
