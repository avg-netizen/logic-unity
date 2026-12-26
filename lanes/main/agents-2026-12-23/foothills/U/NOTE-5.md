# Region U, fifth climb: ≤₁ over sums, with + forgotten (lane F, 26 December 2026)

Order 1 only. Orders 2 and 3, labelled patterns, E and I are not treated. Grades: [Lean]; [hand], without a second reader; [computed]; [literature].

The base is (0, +, "is a power of ω") as in `../L/NOTE-4.md` (p′ there). ≤₁ is built over it, and then only < and ≤₁ are kept. κ* is the ordinal of Π¹₁-CA₀. For (0, +) without the predicate the same holds if the points have the same losses; that part rests on the literature, as in `L/NOTE-4.md`.

**Answer** [hand; it uses the names of `L/NOTE-4.md`, section 3, which are [hand] too]. The monadic second-order theory of (κ*, <, ≤₁) is decidable, and so is that of (ω₁, <, ≤₁). Pairs cannot be coded. The structures repeat very early: (φ(ω^ω, 0), <, ≤₁) and (ω^(ω^(ω^ω)), <, ≤₁) have the same monadic theory.

## 1. What survives of Lemma 1

Not the isomorphism: (0, ε₀) and (ε₀, ε₁) are both "up to the next point that reaches its double", and they have different order types. What survives is this. ⟨γ, y⟩ is the least power x > y with x ≤₁ γ[x], where γ is a term over the base x with parameters ≤ y; it loses exactly at γ[x]. Call y closed if no point ≤ y reaches beyond y.

> **Lemma 1′.** Fix a quantifier depth n. For closed y ≥ the parameters of γ, the type of the open interval (y, ⟨γ, y⟩) does not depend on y. The type of (x, γ[x]] does not depend on the base x, and on the parameters only through the types of the bare well-orders that they give.

So a tail after a closed point is not a copy of the whole, but no sentence of depth n can tell the difference. An expansion is not needed.

## 2. The recursion

Write T for the structure (x, γ[x]] and M for (y, ⟨γ, y⟩). R(X) is a new point that reaches all of X, followed by X. Let γ run through the possible losses, that is, the closed points after x.

- **Start.** T is empty, M is a bare stretch up to the next limit of powers. Its type is that of ω^ω.
- **Next loss.** Behind T comes a bare point, or a point x′ with its whole reach; write V for it. If T has a last point, then
 M becomes (M · R(T))^ω, and T becomes T · V.
 If T has no last point, x reaches all points before a limit, and so the limit: M stays, T becomes T · V. Reaching x′ gives the whole reach of x′, by transitivity; so nothing inside V is a loss.
- **Limit.** M becomes the product of the M · R(T) along a sequence with this limit, and T is the union.

> **The proof below has two gaps** (eighth climb); a complete one is in `LEMMA-1.md`. The statement is unchanged.

*Proof of the recursion and of Lemma 1′*, by induction on x = ⟨γ, y⟩ and on the length of terms. *Next loss:* let δ be the last point of T. A limit of points that reach δ reaches one further, and a point that reaches one further is a limit of points that reach δ (`L/NOTE-4.md`, (ii) and (iii)). So x is the supremum of x₀ < x₁ < …, where xᵢ = ⟨δ, yᵢ⟩, y₀ = y, yᵢ₊₁ = δ[xᵢ]. The pieces (yᵢ, xᵢ) have the type of M, and (xᵢ, δ[xᵢ]] that of T, by induction. *Limit:* the same with losses δᵢ that grow to γ. If the limit has the cofinality of x, as in x·2 = sup of x + a for a < x, the δᵢ have parameters from yᵢ; here Lemma 1′ for smaller points is used. *Second part of Lemma 1′:* a power of the class K₀ in (x, γ[x]] that no point before it (after x) reaches is some ⟨η, b⟩ with b closed. The interval (b, ⟨η, b⟩) is M for the loss η, a shorter term. All else is bare: the stretches x′·ω^i, and summands a, which appear as a bare order of type a. ∎

**It is the same recursion as for the order alone** (`NOTE-4.md`); only the start differs. There M starts empty, here with a bare stretch of type ω^ω. With the empty start the program below gives the types of `decide.py`. 

> **Correction** (seventh climb). Here stood: "One start leads to ε₀, the other to κ*". That is wrong. The recursion with a fixed bare stretch ω^ω ends at ε₀, too. κ* comes from the growth of the stretch with the point, which types do not show; see `NOTE-6.md`. The theorems of this note are not affected.

## 3. No comparison, so no coding with pairs

This answers question 2. Let x and x′ be far apart, with closed reaches, neither in the reach of the other. The structure is a sum: left part, x with its reach, middle, x′ with its reach, rest. By the composition theorem (Feferman and Vaught; Shelah for sets) the truth of a formula φ(x, x′), even with quantifiers over sets, depends only on the types of these five pieces. There are finitely many types for each depth. So a formula can say "both reaches have type s", but not "both reaches have the same parameter": for each φ there are different parameters that it does not separate. The coding of `NOTE-4.md`, section 5, needs an exact comparison (there: +, or "x and y reach equally far"). This holds for each relation in which every point reaches an interval and these intervals are nested or disjoint. If such a structure is undecidable, it is so because the *order in which types occur* is complicated, not because two copies can be compared. So only the course of the types has to be controlled.

## 4. The course of the types

**Constant.** As γ grows with fixed parameters, the right ideals of M fall, and `steady` [Lean] applies: for each depth n the type of M is constant from some loss on.

**Computable up to each class.** Let X₀ be the bare stretch, and X_{h+1} the structure M after γ has run through X_h. These places are cofinal in κ*, as in the classes K_m. To run through a structure X one needs only finite data: for each pair of types (T, M) of depth n, the pair after X. This map is given for a point and for R(V), it is composed for sums, and for ω copies of X it is repeated until the pairs repeat; M is then constant and is the limit. To get this map for M itself one runs with "type and map" in the place of types. So class h needs h such layers, each of them finite, and the type of X_h can be computed for each h and n.

**The certificate.** Let p be the type of M at a stage c. Let N₀ be the types of T up to the first point x′ in the tail that reaches c[x′], and Q₀ those from c up to there. Let Q be the least set with Q₀ ⊆ Q and p·R(s)·u ∈ Q for s ∈ Q, u ∈ N₀ ∪ Q or empty. *Check:* (p·R(s))^ω = p for all s ∈ Q.

- *Absorption.* u·p = p for u in N₀ ∪ Q. For u in N₀: the interval (y, ⟨c, y⟩) begins with a copy of u up to a closed point y′, and (y′, ⟨c, y⟩) is again M for c (Lemma 1′). For p·R(s)·u: by induction, and p·R(s)·p = p follows from the check.
- *If the check holds, M has type p for ever.* Induction on the losses. In a T beyond this stage take the first top point x₁ with the greatest loss, read as a term; it exists, since T is closed, and the loss is ≥ c. Its loss may have a parameter between x and x₁. Let b be a closed point of T that is ≥ this parameter and < x₁. The interval (b, x₁) has type p, and by absorption so has (x, x₁). So T has type p·R(s)·u with s ∈ Q, and u is the type of a shorter segment.
- *If M is constant from c on, the check holds.* Each element of Q is a type of some T from c on: if p·R(s)·u is not in the right order, u begins with p, and p·R(s)·p = p gives p·R(s)·u = u.

> **Theorem 1** [hand]. The monadic second-order theory of (κ*, <, ≤₁) is decidable.

*Proof.* For depth n compute the stages h = 0, 1, 2, … until the check holds. κ* is the supremum of the stages, so (0, κ*) is a product of elements f = p·R(s) with s ∈ Q, of type f^ω = p. The point 0 reaches nothing else. ∎

**Corollary** [hand]. The same for (ω₁, <, ≤₁). The points that reach everything are closed and unbounded, κ* is the first of them, and between two neighbours lies an interval of type p. So the structure is (0, κ*) followed by ω₁ equal blocks.

> **Theorem 2** [hand]. (φ(ω^ω, 0), <, ≤₁) and (ω^(ω^(ω^ω)), <, ≤₁) have the same monadic theory. The first is the least z with z ≤₁ z·ω^ω, the first point that begins a chain of three points; the second is the least z with z ≤₁ z + ω^ω.

*Proof.* Below φ(ω^ω, 0) all reaches are bare well-orders. For each n the types of bare orders are already found, again and again, among the a < ω^ω, since ω^k and ω^ω have the same type for large k. M is constant on a final segment of a < ω^ω, with value p, so (p·R(s))^ω = p for every bare s that can still come. So M = p at both places. ∎

So the chain of three is new, but the interval before its first point holds nothing that is not already there far below ε₀.

## 5. Test

`scratch/sums_run.py n H K [alone]` follows the recursion (first-order types of depth n, H classes; K more rounds are run after types repeat, in place of the exact maps of section 4).

| start | depth | types of M along the way | certificate |
|---|---|---|---|
| bare stretch (sums) | 1 | one | from class 1 |
| bare stretch (sums) | 2 | three; last change in class 2 | from class 2 (|Q| = 9), confirmed by running classes 3 to 5 |
| empty (order alone) | 1 | the same two as `decide.py` | from class 1 |
| empty (order alone) | 2 | the same four as `decide.py` | from class 3, confirmed by classes 4 and 5 |
| bare stretch (sums) | 3 | not finished, memory limit 6 GB | |

Absorption (u·p = p for all u in N) was checked too, see the last column of the output; it holds wherever the certificate does. A first version counted "x reaches all points before a limit" as a loss of its own; that was wrong, and the comparison is made with the corrected one. The program tests the recursion against the older procedure for the order alone. It does not test that the recursion is right for sums; that is Lemma 1′.

## 6. What could be wrong

First Lemma 1′ at limits with the cofinality of x, where parameters grow, and the choice of x₁ in section 4, for the same reason. Then the names of `L/NOTE-4.md`, on which all of section 2 rests, and the start below ε₀, where I use the usual rule (ω^(θ + ω^c) reaches c further). The composition argument in section 3 and the algebra of the certificate need none of this.

## 7. Next

1. **A second look at Lemma 1′** by someone who did not write it, before it is used.
2. **The certificate in Lean** (near): finite monoid with x^ω and R; both directions are short.
3. **Which relations may be added?** "x is a power of ω" should do no harm, since it only colours the bare stretches. "x and y reach equally far" gives arithmetic for the order alone; I expect the same here, not worked out. Between them: "y is the next point after x with the same loss" (middle).
4. **Which bases give this recursion?** The start is all that the base contributes here. For a base with more generators the losses would run through a richer T; is the theory always decidable when names exist? (middle)

## For the log

26 December 2026, foothills U, fifth climb (lane F). **The monadic theory of (κ*, <, ≤₁), ≤₁ of order 1 over (0, +, "power of ω"), + forgotten, is decidable** [hand; uses the names of `foothills/L/NOTE-4.md`; `steady` in Lean; recursion run at first-order depth 1 and 2]. Far points cannot be compared (composition), so there is no coding of pairs. The recursion is that of the order alone with another start. (φ(ω^ω, 0), <, ≤₁) and (ω^(ω^(ω^ω)), <, ≤₁) have the same monadic theory. `NOTE-4.md`, section 3, now has a certificate in place of the search. Orders 2 and 3, labelled patterns, E and I not treated.
