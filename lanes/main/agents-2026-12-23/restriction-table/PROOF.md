# The restriction theorem: one table for all levels and all numbers of points

24 December 2026. Paper first; the grade of each cell is in section 0. All statements are equivalences over RCA₀ with a well-ordering statement for a fixed notation, some with BΣ⁰₂. Nothing here is a statement about consistency strength or independence, and none is called new.

## 0. The table

m is a number of the model, possibly nonstandard. WO(m) is the statement "ω^(ω·m) is a well-order", for its names inside the model; WO_c(m) is "N(ω·m) is a well-order", N(X) the names of section 3 of the page. "All m" is one statement, quantified inside the model.

| Level | one standard m ≥ 1 | one m of the model, m ≥ 1 | all m |
|---|---|---|---|
| ω^X, no map | WO(ω^ω): `Res.res_iff` | **WO(m)**: `Ret.ret_iff`, section 3 | WO(ω^(ω²)): `Rea.rea_iff` |
| ω·ξ | WO(ω^ω): `Res.resM_iff` | **WO(m)**: `Ret.retM_iff`, section 4 | WO(ω^(ω²)): `Rea.reaM_iff` |
| β + ξ, β with at most n terms, n standard | WO(ω^ω): `Ref.rebF_iff` | **WO(m)**: `Ret.retF_iff`, section 5 | **WO(ω^(ω²))**: `Ret.retF_all`, section 5 |
| β + ξ, all β, m = 1 | WO(ω^ω): `Ref.rebM_one` | – | – |
| β + ξ, all β, m ≥ 2 | BΣ⁰₂ + WO(ω^(ω²)): `Ref.rebM_iff` | the same: `Ref.rebM_iff` | the same: `Reb.reb_iff` |
| N(X), closed sets of section 3 | **WO(N(ω))**: `Ret.retC_std` | **WO_c(m)**: `Ret.retC_iff`, section 7 | **WO(N(ω²))**: `Ret.retC_all` |

Every cell has a theorem in Lean, in every model of RCA₀. The bold cells are the ones that were missing before this note (`RoadWeakBaseRet*`). So except for β + ξ with all β, there is one rule: *for m points the theorem says that the names over ω·m are a well-order, for all m that the names over ω² are one.* For standard m ≥ 1, WO(m) is WO(ω^ω) (section 2), so the first column is a case of the second.

## 1. Notation

An *exponent below ω·m* is a pair (u, s) with u < m, in lexicographic order; it stands for ω·u + s. A *name* over a linear order E is a nonincreasing finite sequence in E, and names are compared lexicographically; for E = ω·m they are the ordinals below ω^(ω·m). An m-*tuple* s of names is in any order, repeats are allowed. r ≤ s means place by place. A tuple of names over ω is *canonical with r exponents* if the exponents that occur are exactly 0, …, r − 1. Known, for each m of the model:

* (K1) Each tuple over a linear order has exactly one canonical tuple of its type; the type determines it (`can_ex`, `can_typ`, `can_uniq`).
* (K2) Over ω a canonical tuple is the least one of its type (`self_least`).
* (K3) If each sequence of the model of m-tuples of names over ω has a *good pair* (i < j and s_i ≤ s_j), the restriction theorem for m points holds (`res_of_good`; for ω·ξ `resM_of_good`).
* (K4) Boxes: `box_no`. Let W be a well-order of the names over a linear order E. A bad sequence is refuted if there are boxes with measures in E such that the first box contains all terms, and if x and a later y lie in a box b, then y lies in one of finitely many boxes made from b and x, all with smaller measure.
* (K5) An injective function of the model has a subsequence whose values form a set of the model (`thin`).

**Lemma 1.** Let κ_0, κ_1, … be a sequence of the model of canonical m-tuples such that for i < j some place of κ_j is smaller than the same place of κ_i. Then the restriction theorem for m points fails.
*Proof.* By (K1) the types are different. By (K5) we may assume that the set Θ of the types is a set of the model. Let T be a finite list for Θ; its elements are types of κ_x with x ≤ b, say. The least tuple below κ_{b+1} that T gives is some κ_x with x ≤ b by (K2), so κ_x ≤ κ_{b+1}. Contradiction. ∎

## 2. Three facts on well-orders of names

**Lemma 2 (one more top).** If the names over E are a well-order and t is a new greatest element, the names over E ∪ {t} are a well-order.
*Proof.* Let d_n descend. "Some d_n has exactly a leading entries t" is Σ⁰₁ in a; let a be least, for n₀. The number of leading t does not increase along the sequence, so from n₀ on it is a. Cut these off; a descending sequence over E remains. ∎

**Lemma 3 (sums).** WO(m) and WO(k) give WO(m + k).
*Proof.* A name d over ω·(m + k) is d¹ followed by d⁰, where d¹ has the exponents (u, s) with u ≥ m and d⁰ the others; d¹ corresponds to a name over ω·k. If d′ < d, then d′¹ < d¹, or d′¹ = d¹ and d′⁰ < d⁰. Let d_n descend. If for each n there is a later n′ with d¹_{n′} < d¹_n, search gives a descending sequence over ω·k. Otherwise d¹ is constant from some n on, and d⁰ descends. ∎

So WO(m) and WO(m·k) are equivalent for m ≥ 1 and standard k ≥ 1, and WO(m) is WO(ω^ω) for standard m ≥ 1.

**Lemma 4.** WO(m) for all m is WO(ω^(ω²)).
*Proof.* The first exponent of the first term of a descending sequence bounds all first places. ∎

## 3. No map, one number m

**Theorem A.** For each m of the model: the restriction theorem for m points at the level ω^X is WO(m).

*From WO(m).* By (K3) we need good pairs. Let κ be a bad sequence of m-tuples. A box is a list of m conditions: for each place c either none, or a beginning z↾k: the name begins with z↾k and its later exponents are below z_k. The measure is (u, s), u the number of places without a condition and s the sum of the bounds z_k. If x and a later y are in b, then y_c < x_c for some c; let k be the first difference; then y is in the box with x_c↾k at the place c. Either a free place gets a condition, so u decreases, or a bound is replaced by a smaller one, so u is the same and s decreases. The first box has measure (m, 0), and it is the only one with u = m. So the measures lie in ω·m with one more top, and Lemma 2 and (K4) apply.

*To WO(m).* Let d_n descend over ω·m. The *part* d^u of d, u < m, consists of the s with (u, s) in d, in their order. If d′ < d, the first difference lies in one part u: d′^v = d^v for v > u, and d′^u < d^u. The tuple of the parts need not be canonical. Let N(d) be the least number above all exponents of the parts d^u with u > 0 and above the first exponent of d^0; it is above all exponents of all parts. Replace d^0 by P(d^0, N(d)), where P(z, N) is z with each exponent < N used once more, `Pad N z`. The new tuple uses exactly the exponents below N(d), so it is canonical. If d′ < d with the difference in the part u > 0, that place is smaller. If the difference is in the part 0, then N(d′) ≤ N(d), because the parts u > 0 agree. If N(d′) = N(d), then P(d′^0, N) < P(d^0, N) (`pad_lt`). If N(d′) < N(d), the first exponent of P(d^0, N(d)) is N(d) − 1, and that of P(d′^0, N(d′)) is smaller, or this name is 0. So Lemma 1 applies. For m = 0 there is no part, and no descending sequence. ∎

The older proof of `rea_low` used one more point, ω^d + … + 1. With the choice of N(d) it is not needed.

## 4. ω·ξ, one number m

**Theorem B.** For each m of the model: the restriction theorem for m points at the level ω·ξ is WO(m).

A point is here a name over ω + Y: a name over Y followed by a name over ω, and the exponents of the second are fixed by the type. So canonical means: the exponents from Y are 0, …, r − 1, and nothing is required of the others.

*From WO(m).* By Lemma 3, WO(m + m). Cut each of the m names in two; this gives 2m-tuples below ω^ω, which have good pairs by section 3. If the two halves are ≤, so is the name.

*To WO(m).* Let d_n descend over ω·m. The point number u is the finite part d^u alone. The tuple is canonical with r = 0, and different tuples have different types. If d′ < d, a place is smaller. The argument of Lemma 1 applies; the least tuple of the type of κ_x is κ_x itself. ∎

## 5. β + ξ, β with at most n terms, n standard

**Theorem C.** Let n be standard. For each m of the model: the restriction theorem for ξ ↦ β + ξ, m points, all well-orders and all β with at most n terms is WO(m). For all m it is WO(ω^(ω²)).

As before, the finite list may depend on the well-order and on β.

*To WO(m).* β = 0 and the well-order ω; types and least tuples are those of the level ω^X. The proof of Lemma 1 uses only the world ω. So section 3 applies.

*From WO(m).* The proof of `reb_fix` uses that m is standard only for good pairs: *m-tuples of names over n + 1 copies of ω have good pairs*. A name over n + 1 copies of ω is given by its n + 1 parts, so an m-tuple gives an m·(n + 1)-tuple of names below ω^ω. By Lemma 3 we have WO(m·(n + 1)), so there are good pairs by section 3, and if all parts are ≤, so is the name. The other places of the proof hold for each m: the bound for the least tuples of bounded length (`lea_bd`) needs only that β has a standard number of terms.

The second statement follows with Lemma 4. ∎

## 6. The list depends on β, already over one well-order

The page says that the list for β + ξ depends on the well-order, and leaves open whether it depends on β for one well-order.

**Theorem D.** Over ω, for one point and for β = 1 and β′ = ω, both of the form ω^b, there is a set Θ of two types for which no list serves both.
*Proof.* The least closed set around the point β is {0, β}, for each β = ω^b, and the same facts hold in it for all b. So the point β has the same type t for β = 1 and for β = ω. Let u be the type of the point 1 for β′ = ω: this point is not 0 and not a value of ξ ↦ β′ + ξ. Θ = {t, u}. For β = 1 each point that is not 0 is a value of ξ ↦ 1 + ξ, so no point has the type u; the only point of type t is β, so β is minimal, and a list for β contains t. If it served for β′ too, the point ω, the only one of type t there, would be minimal; but 1 < ω has the type u. ∎

## 7. Closed sets of section 3

**The statement.** N(X) consists of the names over the terms x·ω^β and ω^β, x in X, β < ω^ω; a term is a pair (a, β), a = 0 for "no seed" and a = x + 1 for the seed x, and β is a nonincreasing list of numbers, the *marks* of the term. Terms are compared lexicographically, first a. Each finite set of names lies in a least closed set, its *hull* (Lemma 5). The *type* of an m-tuple s over X is the pattern of its hull together with the places of the points of s in it. The restriction theorem for m points: for each set Θ of types there is a finite list T of elements of Θ such that over every well-order X the minimal tuples with a type in Θ are exactly the least tuples of the types in T that occur over X, and below each tuple with a type in Θ there is one of these.

**Theorem E.** For each m ≥ 1 of the model: this statement for m points is WO(N(ω·m)). For all m it is WO(N(ω²)). For standard m ≥ 1 it is WO(N(ω)).

**Lemma 5.** The hull of `hull` is the least closed set: 0, 1, the beginnings of the names, the beginnings of their terms (these have one term), and the marks that occur.
*Proof.* Let Y be closed and x in Y. With a name, Y contains its last cut, that is, the name without its last term, and this last term; so by induction all beginnings and all terms. With a term that is not closed, Y contains its last factoring, that is, the term without its last mark, and this mark; so all beginnings of terms and all marks that occur. The induction is over the length, for a bounded formula. ∎

**Lemma 6 (canonical tuples).** Call a tuple of names over ω *canonical with r seeds* if its seeds are 0, …, r − 1 and its marks leave out at most one number at a time. The type determines the canonical tuple; every type has one; over a well-order with at least r elements, the canonical tuple with the first r elements as seeds is the least tuple of its type; over a linear order with fewer elements the type does not occur.
*Proof.* Every pattern has exactly one canonical copy, and its least copy over an order comes from it by putting in the first elements (`can_ex`, `can_uniq`, `can_ren`, `leaD_ex`). Copies of the hull of s are the hulls of the tuples of the same type, and the points are at the given places. The seeds and marks of the hull are those of the points. ∎

**Lemma 7.** Good pairs for m-tuples of names over ω give the restriction theorem for m points.
*Proof.* As for (K3). Let κ ≤ λ be canonical. The largest seed of κ occurs in a first term of a point, and the same place of λ has a first term that is not smaller; so λ has at least as many seeds as κ. So if λ occurs over X, then κ does, and putting in the first elements keeps ≤. By good pairs, the set of canonical tuples with a type in Θ has only finitely many minimal elements, and one lies below each. T is the list of their types. ∎

*From WO(N(ω·m)).* The boxes of section 3, with terms as entries. A bound is now a term (a, β). The measure of a box is (u; A; B): u the number of free places, A the sum of the a of the bounds, B the lists of the bounds put together into one nonincreasing list. Put together, lists are strictly monotone in each argument: compare, for the largest mark whose number of occurrences changes, these numbers. If a bound is replaced by a smaller one, either its a decreases, so A does; or a is the same and its list decreases, so B does. The triples (u; A; B) with u < m, in lexicographic order, are terms over ω·m: to (0; 0; B) belongs the term without seed and with the list B, to (0; A + 1; B) the seed (0, A), to (u; A; B) with u ≥ 1 the seed (u, A). The first box has measure (m; 0; ∅), above all others. Now Lemma 2 and (K4) apply.

*To WO(N(ω·m)).* First two maps.

* *Lists.* For a list β with first mark b put β⁺ = P(β, b + 1), the list with each mark ≤ b used once more, and ∅⁺ = ∅. The marks of β⁺ are 0, …, b without a gap, and β′ < β gives β′⁺ < β⁺, as in section 3.
* *Seeds.* Let z be a name over ω whose seeds are below N. Q(z, N) is the name with these terms: for each term (a, β) of z the term (a, β⁺0), that is, β⁺ with one more mark 0; and in addition the seeds (j + 1, ∅), j < N, each once. Sorted: the seed j follows all terms (j + 1, …) of the first kind. So the k-th term of z, with a = j + 1, is the entry number k + (N − 1 − j) of Q(z, N), and with a = 0 the entry number k + N; and the seed j is the entry number c + (N − 1 − j), c the number of the terms of z with a > j. The seeds of Q(z, N) are 0, …, N − 1. If z′ < z have seeds below N, then Q(z′, N) < Q(z, N): let k be the first difference and p the place of the k-th term of z in Q(z, N). Before p the two names agree, because these entries depend only on the first k terms. At p stands (a, β⁺0) in Q(z, N). In Q(z′, N) stands there (a, β′⁺0) with β′ < β, if the k-th term of z′ has the same a; otherwise, for a ≠ 0, the seed (a, ∅); for a = 0 nothing. This is smaller in all cases.

Let d_n descend over ω·m. The part d^u, for u > 0, consists of the terms with a seed (u, i), written as a name over ω with the seed i; the part d^0 of the terms with a seed (0, i) and of those without a seed. The first difference of two names lies in one part. Let N(d) be the least number above all seeds of the parts u > 0 and above the first seed of d^0. The points are: d^u with each β replaced by β⁺, for 0 < u < m, and Q(d^0, N(d)). Their marks have no gap, their seeds are those below N(d). So the tuple is canonical. For d′ < d a place is smaller: as in section 3; if N(d′) < N(d), then the first term of Q(d^0, N(d)) has the seed N(d) − 1, and Q(d′^0, N(d′)) has only smaller seeds. So the proof of Lemma 1 applies, with Lemma 6. ∎

*All m, standard m.* The first seed of the first name of a descending sequence bounds the u; so WO(N(ω·m)) for all m is WO(N(ω²)). Lemma 3 holds with terms instead of exponents: a name over ω·(m + k) is a name over the seeds (u, i) with u ≥ m, followed by a name of N(ω·m). The names of the first kind are among those of N(ω·k). So WO(N(ω)) gives WO(N(ω·m)) for standard m. ∎

*In Lean* (`RoadWeakBaseRet{Typ,Nam,Box,Mrg,Low,Clo}`) three details differ. The empty list is raised to the list with the one mark 0, so every raised list is nonempty and no further mark 0 is added (`st`). Q(z, N) is made by merging z with the list of the seeds, and the comparison is proved for merging in general (`mrg_lt`); the numbers of the places are not used. In the upper bound each measure gets a seed (u, A), also (0; 0; B); this is enough, because the first box still lies above all others.

## 8. What this does not say

* β + ξ with all β, for each m ≥ 2, has the strength of all m at once; so there is no cell of its own for "one m".
* Mixed levels (several of the maps at once), and maps at the level of closed sets, are not in the table.
* The proofs of section 7 use the calculus of section 3 of the page, which has one measure in each structure.
