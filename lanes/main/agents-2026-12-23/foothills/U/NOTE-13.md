# Region U, seventeenth climb: how many classes for depth n over sums (lane F, 26 December 2026)

Order 1 only. Orders 2 and 3, labelled patterns, E and I are not treated. Grades: [Lean]; [hand], without a second reader; [computed]. ≤₁ is resemblance over 0, +, "is a power of ω"; + is then forgotten. K_h, ν_h, κ* as in `NOTE-11.md`, H2; N1–N5 as in `LEMMA-1.md`; (F1), (F2) as in `../L/NOTE-4.md`, section 2.

Let **P_h = (0, ν_h(0))** with < and ≤₁, and k(n) the least k such that all P_h with h ≥ k have the same type of depth n. Then this is the type of (0, κ*), too.

**Answer.** The same bounds as over the order alone, with classes in place of steps of the tower:

| | Bound | Grade |
|---|---|---|
| simple lower bound | k(n) ≥ 2ⁿ − 2 | hand, short, directly over sums |
| upper bound | k(n) ≤ N², N the number of types of depth n (with quantifiers over sets) | algebra and the side of ε₀ Lean (`Run.upper`, `classes`); the passage to sums is H1, H2, H4, H5 of `NOTE-11.md` [hand, one reading each] |
| better lower bound | k(n) ≥ T(n/2 − O(log n)), a tower of exponentials | hand |
| exact | k(1) = 0, k(2) = 2 = 2² − 2, first-order | computed (`NOTE-5.md`, section 5: last change in class 2), on the recursion |

So the collapses that a sentence can still tell apart are the first ones, and their number depends on its depth only.

## 1. The upper bound as algebra [Lean, module `RoadFoothillsRun`]

`Run` mentions no relation on the ordinals. Given are a monoid S with maps w and R, w(xy) = x·w(yx); sequences m, t in S up to κ; and a step function g with
m(c + 1) = w(m(c)·R(t(c))); at a limit a, m(a) = w(m(c)·R(t(c))) for arbitrarily late c < a; m(c) a left factor of all later m(a); t(g(l) + a) = m(l)·R(t(l))·t(a) for a < g(l + 1); and each x ≥ g(c) is of the form g(l) + a with c ≤ l < x, a < x.

> **`Run.stop`.** If S has N elements and m does not change from c to the (N + 1)-th step g(g(…g(c))), it never changes later.
> **`Run.upper`.** For every start z, m does not change from step N² on.

The proof is that of `RoadFoothillsSteps.upper`, and nothing about ≤₁ had to be added. Two instances: `run_mod`, the order with colours modulo ω^s, with g(l) = ω^(s + l); s = 0 is the order alone.

> **`classes`.** Let N be the number of types of depth n with quantifiers over sets. For j ≥ N² each such sentence of depth ≤ n has the same truth value in (ε₀, <, ≤₁ᶜ) and in (ω^(s + g^j(z)), <, ≤₁ᶜ), for every start z < ε₀.

*Passage to sums* [hand]. Take s = ω and z = 1. Then g^h(1) = i_h of `NOTE-11.md`, and ω^(ω + i_h) = ν′_h(0). By the Claim there, for y = y′ = 0, P_h has the type of M(i_h). So for h ≥ N² all P_h have the same type; and (0, κ*) has the type of (0, ε₀) on the other side, which is this one. ∎

The algebra was not applied to sums directly: there the positions are terms over a base, not ordinals l with a fixed g.

## 2. The simple lower bound [hand]

> **Lemma 1.** For L ≥ 2 there is a chain of L points, each reaching the next, in P_h iff h ≥ L − 1.

*Proof.* Let x₁ < … < x_L be a chain. A point that reaches a later one lies in K₀. If x ∈ K₀ reaches a later point of K_i and lies in K_i, it lies in K_{i+1}. So x_{L−1} ∈ K₀, x_{L−2} ∈ K₁, …, x₁ ∈ K_{L−2}, and ν_{L−2}(0) ≤ x₁ < ν_h(0), so h > L − 2. Conversely, z ∈ K_{L−2} begins a chain of L points: z, then a point of K_{L−3}, …, a point w of K₀, and w + 1. Points of P_h lose before ν_h(0) by (F1), and ν_{L−2}(0) lies in P_h for h > L − 2, by (F2). ∎

"There is a chain of 2ⁿ − 1 points" needs depth n (`RoadFoothillsSteps.Dy`; that types of depth n decide it is Lean for all structures, `Dy.map`, `Dy.mapM`). So for n ≥ 2 it is false in P_h for h = 2ⁿ − 3 and true from h = 2ⁿ − 2 on. Hence k(n) ≥ 2ⁿ − 2. ∎

## 3. Words over sums [hand]

For v < κ* let C(v) be the set of the points ≤ v that reach v; the letter of x ∈ C(v), x ≠ v, is the number of points that x reaches and the next point of C(v) does not. As in `RoadFoothillsWords` the word of v has one letter for each point of C(v) before v.

> **Lemma 2.** (a) Every finite word b₁ … b_W of natural numbers is the word of some v < κ*, W ≥ 1. (b) Words of length W occur in P_h exactly for h ≥ W. (c) C(v) is finite for every v < κ*.

*Proof.* (a) Work backwards. Let η_W[z] = z + 1 + b_W, and η_i[z] = ℓ(⟨η_{i+1}, z⟩) + b_i, read over z. These are terms without parameters. Put x₀ = 0, x_i = ⟨η_i, x_{i−1}⟩, that is, the least point of K after x_{i−1} that reaches η_i of itself, and v = x_W + 1. By N1 the loss of x_i is exactly η_i[x_i]. So x_W reaches v and b_W points more, and x_i reaches exactly b_i points further than x_{i+1}. By transitivity all x_i reach v.
Let u be another point < v that reaches v. Then u ∈ K, and u lies strictly between x_{i−1} and x_i for some i. It reaches x_i, so it reaches η_i[x_i] ≥ η_i[u] (N2), against the choice of x_i as the least such point. So C(v) = {x₁, …, x_W, v}.
(b) By Lemma 1, h ≥ W is necessary. It is enough: *x_i < ν_{W+1−i}(y) with y = x_{i−1}, and the same over every base y.* For i = W: ν₁(y) reaches the next point of K₀, so everything up to η_W + 1, and by N4 some earlier point after y reaches η_W of itself. For i < W let z = ν_{k+1}(y), k = W − i. By induction ⟨η_{i+1}, z⟩ < ν_k(z), and by (F1) it loses before ν_k(z). So z reaches η_i[z] + 1, and again by N4 x_i < z. For i = 1 and y = 0: x₁ < ν_W(0), and x₁ loses before ν_W(0) by (F1); v is in its reach.
(c) Let x₁ < x₂ < … be infinitely many points of C(v). Each reaches the next, so all lie in K₀. If all lie in K_m, each reaches a later point of K_m, so all lie in K_{m+1}. So x₁ lies in every K_m and is ≥ sup ν_m(0) = κ* (H2). Contradiction. ∎

> **`RoadFoothillsWords.translation'`** [Lean]. Let Q be any reflexive relation on ordinals such that in (κ, <, Q) each C(v) is finite and every finite word is the word of some v. Then a first-order sentence φ is true in some finite word with letters ≤ B iff `star B φ` is true in (κ, <, Q).

By (a) and (c) this applies to (κ*, <, ≤₁) over sums. (The empty word belongs to v = 0.) If the shortest word for φ has length W, `star B φ` is false in P_h for h < W and true for h ≥ W. With the sentences of `NOTE-12.md`, section 3, this gives the better lower bound. ∎

This does not use Lemma 1′ or the comparison, only the names (N1, N2, N4), (F1), (F2) and H2.

## 4. One line on the theory

> **Corollary.** The first-order theory of (κ*, <, ≤₁ over sums), and with it the monadic one, is not elementary.

Grades: the translation [Lean], its two hypotheses over sums [hand, Lemma 2 (a), (c)]; words [literature with a short step by hand, `NOTE-12.md`, section 3b]. That both theories are decidable is [hand] (`NOTE-5.md`, on Lemma 1′).

*A second way.* By `NOTE-11.md` the theory is that of (ε₀, <, ≤₁ᶜ), colours modulo ω^ω. There the chain lemma holds with exponents ω + j_i, j_i = ω^(ω + j_{i+1}) + b_i, by the same computation as for the order alone.

## 5. What could be wrong

Section 3 (b) was checked by one person; the indices matter for the sharp statement only, not for the corollary. The upper bound rests on the comparison. In section 3 (a) one uses N1 for terms whose value adds a finite number to a loss; these are terms by clause (a) in `LEMMA-1.md`.

## 6. Next

1. **The exact k(3)** (middle): is it 6?
2. **The gap** between n/2 and n in the height of the tower (near, probably standard).

## For the log

26 December 2026, foothills U, seventeenth climb (lane F). **Over sums the types of depth n of (0, ν_h(0)) change at least up to class 2ⁿ − 2 [hand] and not after class N²** [algebra and the side of ε₀ Lean, `RoadFoothillsRun.Run.upper`, `classes`; passage hand]. Words of length W occur exactly from class W on [hand], so the first-order theory of (κ*, <, ≤₁) is not elementary either. Orders 2 and 3, labelled patterns, E and I not treated.
