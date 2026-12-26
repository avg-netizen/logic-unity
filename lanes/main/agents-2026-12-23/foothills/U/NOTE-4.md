# Region U, fourth climb: the theory of (ε₀, <, ≤₁) (lane F, 26 December 2026)

Order 1 over the order alone. Orders 2 and 3, labelled patterns, E and I are not treated. Grades: [Lean]; [hand], without a second reader; [computed]; [literature].

**Answer.** The theory of (ε₀, <, ≤₁) with all quantifiers is decidable, and even the monadic second-order theory (quantifiers over all subsets) [hand; the algebraic core `steady` in Lean; the procedure runs for first-order depth 1 and 2]. For each sentence there is c < ε₀ such that it has the same truth value in ω^a for all a with c < a ≤ ε₀. So the types of the tower ω, ω^ω, ω^(ω^ω), … do not merely repeat periodically: they become **constant**. If one may also ask whether two points reach equally far, or if + is added, the theory is undecidable (section 5).

This corrects `NOTE.md`, section 5: there I said that "the greatest length of a chain is even" is a monadic statement. It is not; otherwise the types of the steps would not become constant.

> **In Lean since the sixth climb (first-order part, complete).** `RoadFoothillsTower.sentences`: let ≤₁ be any relation on the ordinals with the defining property `ResP` over the order alone. For each first-order sentence φ in < and ≤₁ there is c < ε₀ such that φ has the same truth value in (ω^a, <, ≤₁) for all a with c < a ≤ ε₀. No hypothesis is left: the rule for the reach is proved from the definition, too.
>
> | Here | Lean |
> |---|---|
> | the rule for the reach, below ε₀ (section 1; known from Carlson) | `RoadFoothillsRule.rule` |
> | Lemma 1 | `RoadFoothillsRule.rel_shift`, `RoadFoothillsTower.isoShift` |
> | Lemma 2 (1), (2), (3), (4) | `iso_succ`, `iso_lim`, `iso_down`, `iso_A` in `RoadFoothillsTower` |
> | all M(a), a ≤ ε₀, and A(a), a < ε₀, are built from the empty structure by sums, ω-sums and R | `RoadFoothillsTower.built` |
> | types of depth n: finitely many; sums, ω copies and R respect them; (xy)^ω = x(yx)^ω | `RoadFoothillsTypes` (`Cl n`, `eqv_gsum`, `same_rt`, `w_mul`) |
> | Theorem 1 for first-order types | `RoadFoothillsTower.constant` |
>
> By hand only: quantifiers over sets, the procedure (section 3), and sections 4 and 5.

## 1. Every tail looks like the whole

Let ρ(a) be the reach: θ + ω^a reaches θ + ω^a + ρ(a) and no further. By the rule in print, for h at most the last exponent of a,

 ρ(0) = 0, ρ(a + ω^h) = ρ(a) + ω^h + ρ(h).

The reach depends only on the last exponent.

> **Lemma 1.** Let y < ω^a. Then ξ ↦ y + ξ is an isomorphism from (0, ω^a) onto (y, ω^a) for < and ≤₁.

*Proof.* It is a bijection that keeps the order. y + ξ has the same last exponent as ξ > 0, so both reach the same distance. ∎

Call y *closed* if no point ≤ y reaches beyond y. Write M(a) for the structure (0, ω^a), A(a) for (0, ρ(a)], R(X) for one new point that reaches all of X, followed by X, and a product for "one after the other, with no relation across". Let β(a) = M(a) · R(A(a)). This is (0, ω^a + ρ(a)], the points up to ω^a and its reach.

> **Lemma 2.** (1) M(c + 1) = β(c)^ω, that is ω copies of β(c). (2) If a ≤ ε₀ is a limit and c₀ < c₁ < … has supremum a, then M(a) = β(c₀) · β(c₁) · … . (3) For c < a, M(a) = M(c) · Y for some Y. (4) If a = ω^{h₁} + … + ω^{h_m} is a normal form, A(a) = β(h₁) · … · β(h_m).

*Proof.* By Lemma 1, what follows a closed point y looks like (0, …) again. For (2) take the closed points y₀ = ω^{c₀} + ρ(c₀), yᵢ₊₁ = yᵢ + ω^{cᵢ₊₁} + ρ(cᵢ₊₁). (1) is the same with all cᵢ = c. For (3), no point below ω^c reaches ω^c. For (4), ρ(a) is closed, and ρ(a + ω^h) = ρ(a) + ω^h + ρ(h). ∎

So the whole structure is built from one point by sums, sums of ω copies, and R. This is what was missing in `NOTE.md`: there the types depended on a memory that grew with the tower.

## 2. The types become constant

Fix a quantifier depth n. Monadic types of depth n form a finite monoid S with operations x·y, x^ω and R, all computable (Büchi, Shelah). Let m(a) be the type of M(a), and b(a) = m(a) · R(type of A(a)) that of β(a).

> **Theorem 1** [algebra: Lean, `steady`; the use of it: hand]. There are c < ε₀ and p ∈ S with m(a) = p for all a with c < a ≤ ε₀.

*Proof.* By Lemma 2 (3) the right ideals m(a)·S fall as a grows. S is finite, so they are the same from some c on. Let d ≥ c, e = m(d), f = b(d) = e·r. Then m(d + 1) = f^ω, and e = f^ω·z for some z, so f·e = f·f^ω·z = f^ω·z = e. All e of this kind are right multiples of each other. So for two such f, g we get f·g = g and g·f = f, and

 f^ω = (g·f)^ω = g·(f·g)^ω = g·g^ω = g^ω.

(`idem_eq`; only (xy)^ω = x(yx)^ω is used.) So all successors have the same type p. At a limit a, take c₀ < c₁ < … with supremum a and all b(cᵢ) the same element f, by finiteness. Then m(a) = f^ω = p. ∎

**Corollaries.**
- No monadic sentence is true in ε₀ and false in ω^a for unboundedly many a < ε₀. Each step of the tower can be defined ("the least point that begins a chain of k + 1 points", `NOTE-3.md`), but only by longer and longer formulas.
- "The longest chain has even length" is not expressible for the structures ω^a, a < ε₀.
- m changes at most twice for each class of right ideals of S, and only at successors.

## 3. The procedure

(Rewritten in the fifth climb: a certificate in place of the search for the next change.)

*What is checked.* Take a place c with value p = m(c). Let N₀ be the set of types of A(x), x < ω^c, and let Q₀ be the types of A(x) for c ≤ x < ω^c. Let Q be the least set that contains Q₀ and, with s, also p·R(s)·u for each u in N₀ ∪ Q. The certificate is: **(p·R(s))^ω = p for all s in Q.** If it holds, then m(x) = p and the type of A(x) is in Q for all x ≥ c, by induction on x. Successors: m(x + 1) = (p·R(s))^ω with s in Q. Limits: a product of elements p·R(s) with s in Q; one element f = p·R(s) can be taken for all factors, as in Theorem 1, and f^ω = p. For A(x) with x ≥ ω^c the first exponent h₁ of x is at least c, so A(x) = M(h₁)·R(A(h₁))·A(x′) with x′ < x, of type p·R(s)·u. So the finite data at c decide everything after c.

*Why it is found.* Let c be so large that m is constant from c on (Theorem 1). Then each s in Q is the type of A(x) for some x ≥ c, and so the certificate holds, since m(x + 1) = p. To see this, let s be the type of A(δ), δ ≥ c, and u that of A(ε). If no exponent of ε is greater than δ, then p·R(s)·u is the type of A(ω^δ + ε). Otherwise u = p·R(s₁)·u₁ where the first exponent of ε is > δ ≥ c; and p·R(s)·p = p, because p = (p·R(s))^ω. So p·R(s)·u = u, which is the type of A(ε). The places c = 1, ω, ω^ω, … are cofinal in ε₀, and the data at each of them can be computed (`NOTE-5.md`, section 4). So one goes through them until the certificate holds. ∎

> **Theorem 2** [hand]. The monadic second-order theory of (ε₀, <, ≤₁) is decidable. So is that of (ω^a, <, ≤₁) for each a < ε₀, uniformly in a.

(ε₀ is the point 0, which reaches nothing else, followed by M(ε₀).)

**Test** (`scratch/decide.py`, first-order types; `scratch/steptypes.py` computes the types directly along fundamental sequences). For 17 exponents a up to ω² + ω both ways give the same types of M(a) and A(a), for n = 1 and n = 2.

| depth n | m constant from | N constant from | elements of N |
|---|---|---|---|
| 1 | 1 | 1 | 2 |
| 2 | ω + 1 | ω + 1 | 11 |
| 3 (not finished, memory limit 9 GB) | last change seen at ω·3 + 1 | last change seen at ω·4 + 1 | more than 10,000 |

## 4. Beyond ε₀

A point reaches every later point iff it is a multiple of ε₀, not 0. Between two such points lies a copy of M(ε₀). So (λ, <, ≤₁) is ε₀ followed by blocks "one point that reaches everything, then M(ε₀)", one for each multiple of ε₀, and the last block may be cut off.

> **Corollary** [hand]. For each countable λ the monadic theory of (λ, <, ≤₁) is decidable, and so is that of (ω₁, <, ≤₁).

*Proof.* λ = ε₀·μ + δ with δ < ε₀. The monadic theory of (μ, <) is decidable (Büchi), the blocks have a computable type, and the rest is given by the normal form of δ. For ω₁ take μ = ω₁. ∎

So over the order alone resemblance of order 1 adds nothing undecidable to the order, at any height.

## 5. The boundary

> **Theorem 3.** The first-order theory of (ω^ω, +, ≤₁), with ≤₁ still over the order alone, is undecidable. For (ε₀, +, ≤₁) it computes true arithmetic.

*First part* [literature for the last step]. For x < ω, ω^x is the power of ω that reaches exactly x further. So the partial map x ↦ ω^x is definable, and the theory of (ω^ω, +, x ↦ ω^x) is undecidable (Bès, as quoted in Bès and Choffrut, arXiv 1803.01418).

*Second part* [hand]. ρ is strictly increasing. So for powers x = ω^h, y = ω^{h′} with h ≥ h′, the point w = ω^{ω^h + ω^{h′}} is the only power with

 reach of w = (x and its reach) + (y and its reach).

This is a formula in + and ≤₁: **a point holds a pair, and shows it in its reach.** With x + x + y and x + y + y one can hold the direction of the pair too. An ordinal holds a finite set of powers, those in its normal form, and membership is definable: x is in e iff e = p + x + q with p + x + q ≠ p + q. So quantifiers over ordinals are quantifiers over finite binary relations on the powers ω^n, n < ω. This gives addition and multiplication of numbers. ∎ (`scratch/pairs.py` checks the uniqueness of the pair on 676 pairs, and the rule for ρ.)

> **Theorem 4** [hand]. Let x ~ y mean: x and y reach equally far (the same ρ; this is the same as "the same last exponent"). The first-order theory of (ε₀, <, ≤₁, ~) computes true arithmetic. So it is undecidable.

*Proof.* Order the classes of ~ by their least points; this is the order of the exponents. Let w have last exponent a = ω^{h₁} + … + ω^{h_m} in normal form. Its reach is β(h₁) · … · β(h_m). Call y *on top of w* if w reaches y, w < y, no point strictly between w and y reaches y, and no later point in the reach of w has a greater class. These y are exactly the m points with last exponents h₁, …, h_m: a point in the part M(hᵢ) before the i-th of them has a smaller exponent than it, a point in its reach is reached by it, and the reach of a point with exponent h has only exponents below h. So the class of w shows the list of the classes h₁ ≥ … ≥ h_m. The numbers are the classes of the exponents n < ω; they lie before the first point that begins a chain of three. A class h = ω^k + ω^{k′} holds a pair of numbers, also with direction (ω^k·2 + ω^{k′} or ω^k + ω^{k′}·2). A class above that, ω^{h₁} + … + ω^{h_m}, holds a finite set of pairs. Quantifiers over points are then quantifiers over finite relations on the numbers. ∎

**So the boundary is sharp, and it has one name: comparing two copies.** < and ≤₁ are decidable with all quantifiers over sets. With the one question "do these two points reach equally far?" first-order logic already gives arithmetic. In particular ~ is not definable from < and ≤₁, not even with quantifiers over sets.

So + is not definable either, not even on small numbers. The danger named in the task, that the reach shows a sum, is real: ρ(a + b) is a sum. But without + it can only be read *as a structure, up to n-equivalence*, never compared with another copy. What stands behind a point is a copy, and there is no way to say that two copies far apart are the same.

## 6. In print

- Composition of monadic types, and decidability for ordinals: Büchi; Shelah.
- **A close result the other way:** Colcombet and Rabinovich (CSL 2025) show that monadic logic of order with the predicate "the set X has order type ω^ω" is undecidable. Here ω^ω and all higher steps are definable *points*, and the theory stays decidable. The difference: the predicate speaks about every set X, and ≤₁ only about the places of the ordinal itself.
- *Not found* (short search, general words): a statement about the theory of ordinals with ≤₁, first-order or monadic, or an ordinal version of nested words with such a finite algebra. This is no proof of absence.

## 7. What could be wrong

Lemma 1, the rule for the reach, Lemma 2 and the first-order part of Theorem 1 are in Lean. For quantifiers over sets what is missing in Lean is that sums and R respect the monadic types (in print for sums). Section 3 is by hand; `decide.py` (the older search) and `sums_run.py ... alone` (the way of `NOTE-5.md`) give the same types at depth 1 and 2, and the certificate holds there. The program computes first-order types only; for monadic types the same steps apply, but I did not run them.

## For the log

26 December 2026, foothills U, fourth climb (lane F). **The monadic second-order theory of (ε₀, <, ≤₁), order 1 over the order alone, is decidable** [hand; algebraic core `RoadFoothillsSteady.steady` in Lean; run for first-order depth 1 and 2]. For each sentence the truth value in ω^a is constant for all large a ≤ ε₀, so the types of ω, ω^ω, ω^(ω^ω), … become constant; "the greatest chain length is even" is not expressible (correction of `foothills/U/NOTE.md`, section 5). Reason: every tail of (0, ω^a) is isomorphic to the whole. The same for all countable ordinals. With + the first-order theory is undecidable already on ω^ω [definition of x ↦ ω^x by hand; the last step in print], and on ε₀ it computes true arithmetic [hand]: a point holds a pair and shows it in its reach. The same with only the relation "x and y reach equally far" added to < and ≤₁ [hand]. Orders 2 and 3, labelled patterns, E and I not treated.
