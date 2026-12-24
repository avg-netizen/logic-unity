# look-std: "look the same" on ℕ, and one list for many pairs (well-order, β)

24 December 2026, Claude (Opus 5.6), subagent. (a) is one module, `lean/LogicUnity/CrossRepo/RoadWeakBaseLokStd.lean`, namespace `WeakBase.Lok`. (b) is a proof on paper. Nobody but the author has read either.

**Answer.**

* (a) On ℕ, `LookM` and `LookB` are `Level.Same` of `rep S` [Lean].
* (b) **Yes.** In a model of RCA₀ with BΣ⁰₂ let two pairs (X, β), (X′, β′) have the same patterns with a copy. Then a list that serves one of them for a set Θ of types serves the other for Θ, for every number m of points [hand]. BΣ⁰₂ is used only for the least copies in the two worlds. The patterns with a copy are the same iff β and β′ have the same number of terms, with equalities at the same places, and the gaps between their exponents have the same numbers of elements (Lemma 3). The gap above all exponents of β may even differ (Theorem 2), and apart from this the condition is necessary if β, β′ ≠ 0 and neither well-order ends with the largest exponent (Theorem 3).

## 1. Weak points and what is missing

1. **(b) is not in Lean.** I estimate 250 lines; the order was "only if it is short". Section 3 is written so that it can be formalized: the main step (Lemma 2) needs only the least number principle for a bounded condition.
2. The control for (b) is a computation with small finite well-orders, where "infinite gap" is replaced by "long enough" (section 5). It tests the order of the least tuples and two examples for Theorem 3, not nonstandard numbers.
3. Theorem 1 does not say that a list exists. That is the restriction theorem, with its own strength.
4. Theorem 3 leaves out β = 0 and worlds without an exponent above those of β. There the condition is not necessary: over a well-order with one element, β = 1 and β′ = 2 have only types of tuples of zeros in common, and a common list exists for each Θ, by joining two lists.
5. `lookB_true` asks that B and B′ name the same ordinal. `LookB` in the models allows different values; that has no counterpart in one level `rep S`.
6. `Lies` and `Few` of the models are still not compared with `Level.Lies`, `Level.Few`. With (a) and `Lst.patM_of`, `Lst.patB_of` the first one is a short step *(hand)*; `Few` there counts families of copies, here data.

## 2. (a) in Lean

| Name | Line | Content |
|---|---|---|
| `Look` | 24 | `LookM` and `LookB` at once, for a family of worlds `Omr.Sys S` |
| `look_core` | 82 | **`Look` of y, y′ iff `(rep S).Same ρ ρ′`, for names y, y′ of the points ρ, ρ′**; the tuples need not be closed or increasing |
| `lookM_true` | 97 | **ω·ξ: `LookM` is `Same` of `rep (ω · ·)`** in the worlds ω^(ω + κ), ω^(ω + κ′) |
| `lookB_true` | 102 | **ξ ↦ β + ξ: `LookB` is `Same` of `rep (β + ·)`** in the worlds ω^κ, ω^κ′, if B and B′ name the same β |

*Argument.* If the points at some places are a copy of a pattern P with at least one place, then their names form a closed tuple; by hypothesis the names at the same places in the other world form a closed tuple with the same datum; so the two sets are isomorphic (`Sys.iso`), and the points in the other world are a copy of P (`copy_of_iso`). For a pattern without places there is nothing to show. The other direction is the same with `rep_iso`.

## 3. (b): the proof

*Added later: this section is now in Lean, `RoadWeakBaseOnl*.lean`. Second reading: `details-read`. Theorem 2 had a gap (the first g elements of the top gap), in Theorem 3 two points are enough, and the last sentence on `no_common` and `no_common_base` says too much; see `one-list/NOTE.md`, section 3.*

*Setting.* A model of RCA₀. X, X′ are well-orders, β = ω^{b₁} + … + ω^{b_n} with b₁ ≥ … ≥ b_n in X, and β′ in X′; n may be nonstandard. A closed tuple is one for ξ ↦ β + ξ. "Least copy" is least at every place. The *type* of an m-tuple is the datum of the least closed tuple around it, with the places of the points. A list T *serves* (X, β) for Θ if its entries are in Θ, the minimal m-tuples with a type in Θ are exactly the least tuples of the types in T, and below each m-tuple with a type in Θ there is one of these (`Ref.Srv`).

**Facts used.** (F1) Two closed tuples with one datum have a bijection between their exponents that keeps the order and carries one tuple to the other. If β is a member, then β′ is the member of the other tuple at the same place, since β = β + 0; so the bijection takes b_i to b′_i. Conversely, an increasing map of the exponents that takes b_i to b′_i keeps the datum, and closed tuples go to closed ones. (F2) Under BΣ⁰₂ each closed tuple has a least copy (`lea_iff`). (F3) Each finite set of names has a least finite closed superset (`least_sup`). (F4) If a type t occurs, it has a least tuple s_t: the points at the places in the least copy of its datum. (F5) Closed parts at the same places of two tuples with one datum have the same data (`Lsn.lookB`); so the type of members at given places depends only on the datum.

Call a finite set E of exponents of X that contains all b_i *low* if: whenever e ∈ E, f ∈ X, f ∉ E and f < e, there is an i with f < b_i ≤ e. In words: in each gap between the exponents of β, E has the first elements of the gap.

**Lemma 1.** *Let y be a closed tuple that contains β and is the least copy of itself. Then the set E of its exponents is low.*
*Proof.* Let e ∈ E, f ∉ E, f < e. Let e₀ be the least element of E above f. If e₀ is some b_i, we are done, since e₀ ≤ e. If not, replace e₀ by f in all members. No element of E lies between f and e₀, so the order of the exponents is kept, and all b_i stay. By F1 this is a copy of y. The members with the exponent e₀ have become smaller, the others are unchanged. So y is not least. ∎

**Lemma 2.** *Let y, z be closed tuples over X that contain β, and y′, z′ closed tuples over X′ that contain β′, y′ with the datum of y and z′ with the datum of z. Let the four sets of exponents be low. Then there is an increasing map h from the exponents of y and z to those of y′ and z′ that takes b_i to b′_i, y to y′ and z to z′.*
*Proof.* Let e₀ < e₁ < … be the exponents of y and e′₀ < e′₁ < … those of y′, f_j and f′_j those of z and z′. By F1 the map e_i ↦ e′_i takes the b's to the b′'s, and so does f_j ↦ f′_j.
 (i) *If e_i = f_j, then e′_i = f′_j.* Suppose not, and let i be the least index for which there is a j with e_i = f_j and e′_i ≠ f′_j. By symmetry between y and z let first e′_i < f′_j. If e′_i is not an exponent of z′, then there is a k with e′_i < b′_k ≤ f′_j, since that set is low. So b_k ≤ f_j = e_i, hence b′_k ≤ e′_i, a contradiction. So e′_i = f′_l with l < j. If f_l is not an exponent of y, then there is a k with f_l < b_k ≤ e_i, so b′_k ≤ e′_i = f′_l, hence b_k ≤ f_l, a contradiction. So f_l = e_r, and r < i because f_l < f_j = e_i. But e′_r < e′_i = f′_l, so e′_r ≠ f′_l with e_r = f_l, against the choice of i. If f′_j < e′_i, the same argument with y and z exchanged gives f′_j = e′_l with l < i, and e_l = f_r with r < j; here e_l = f_r, and f′_r < f′_j = e′_l, so e′_l ≠ f′_r. Since l < i, this is against the choice of i.
 (ii) The same holds from X′ to X, by symmetry.
 (iii) *If e_i < f_j, then e′_i < f′_j*, and the same with e and f exchanged. Suppose e′_i ≥ f′_j. Equality is excluded by (ii). So f′_j < e′_i. If f′_j is not an exponent of y′, there is a k with f′_j < b′_k ≤ e′_i, so f_j < b_k ≤ e_i, a contradiction. So f′_j = e′_l with l < i, and by (ii) f_j = e_l < e_i, a contradiction.
 By (i) and (iii) h is well defined and increasing. The condition in (i) is bounded, so the least index exists in RCA₀. ∎

**Theorem 1.** *(RCA₀.) Let each closed tuple over (X, β) and over (X′, β′) have a least copy there; under BΣ⁰₂ this holds. Let the same data have copies over (X, β) and over (X′, β′). If T serves (X, β) for Θ and m, then T serves (X′, β′) for Θ and m.*
*Proof.* The same types occur over both. For a type t that occurs let s_t and s′_t be its least tuples.
 *Claim: for two such types t, u: s_t ≤ s_u at every place iff s′_t ≤ s′_u at every place.* Let y be the least closed tuple around s_t, s_u and β. It is the least copy of itself: let y₀ be the least copy of its datum; the members of y₀ at the places of s_t have the type t by F5 and are ≤ s_t, so they are s_t; the same for s_u; and β is at its place. So y₀ contains y, and both have the same number of members. Let z′ be the least closed tuple around s′_t, s′_u and β′; it is the least copy of itself, too. Let y′ be the least copy of the datum of y over X′, and z the least copy of the datum of z′ over X; both exist, since the same data have copies. By Lemma 1 all four are low; let h be the map of Lemma 2. Let v be the members of z at the places of s′_t in z′. They have the type t, so s_t ≤ v. As h is increasing and takes z to z′, h(s_t) ≤ h(v) = s′_t. But h(s_t) consists of members of y′ and has the type t, so s′_t ≤ h(s_t). So h(s_t) = s′_t, and in the same way h(s_u) = s′_u. As h keeps and reflects the order of names, the claim follows.
 *T serves (X′, β′).* Its entries are in Θ. (1) Let t be in T and s′_t its least tuple over X′. Then t occurs over X, and s_t is minimal there. If s′_t were not minimal, there would be a tuple with a type u ∈ Θ below it and different from it; then s′_u ≤ s′_t, and s′_u ≠ s′_t. By the claim s_u ≤ s_t. If s_t ≤ s_u held, too, the claim would give s′_t ≤ s′_u. So s_u ≠ s_t, against the minimality of s_t. (2) Let s′ be minimal over X′, with the type t ∈ Θ. Then s′ = s′_t. As in (1), with X and X′ exchanged, s_t is minimal over X. So s_t is the least tuple of a type in T, and this type is t. (3) Let r′ have the type t ∈ Θ over X′. Over X there is a type u in T with s_u ≤ s_t. So s′_u ≤ s′_t ≤ r′. ∎

**Gaps.** Let c₁ > … > c_k be the different exponents of β. They cut X into k + 1 gaps; the *top gap* is the one above c₁. A gap has a number g of elements, or it is infinite: for each number g of the model it has g elements.

**Lemma 3.** *The same data have copies over (X, β) and (X′, β′) iff n = n′, b_i = b_{i+1} ⇔ b′_i = b′_{i+1} for all i, and each gap has the same number of elements in X as in X′, or is infinite in both.*
*Proof.* From left to right: take the datum of the least closed tuple around β and the names ω^e, for g elements e of one gap. A copy shows n, the equalities, and g elements in the same gap. From right to left: let y be closed over X; add β. In each gap y uses finitely many exponents. Choose as many in the same gap of X′, for all gaps at once; this needs only bounded collection for a Σ⁰₁ statement. By F1 this gives a copy. ∎

**Theorem 2.** *In Theorem 1 the top gaps may have different sizes: if everything else in Lemma 3 agrees, a list that serves the pair with the larger top gap serves the other one.* (With the hypothesis of Theorem 1 on least copies; it passes to an initial segment, since the least copy of a tuple is below the tuple at every place.)
*Proof.* Let the top gap of X have g elements, and that of X′ more. Let X″ be the part of X′ up to the element number g of its top gap. It is a set and an initial segment, and it contains the exponents of β′. A list that serves (X′, β′) serves (X″, β′) (`Ref.srv_ini`). By Lemma 3 and Theorem 1 it serves (X, β). ∎

So, if BΣ⁰₂ and the restriction theorem for m hold, each Θ has one list for *all* pairs with the same n, the same equalities and the same lower gaps: take the list of a pair whose top gap is infinite; such a pair exists, put the order of the numbers on top of the part of X up to c₁. On ℕ this contains the statement of `Lsn.rebB_lists` that one list serves for all well-orders in which one ordinal β has a name. There the lower gaps agree, because the rank of each exponent is the same.

**Theorem 3.** *(RCA₀.) Let β, β′ ≠ 0, and let both top gaps be nonempty. If for all m and Θ one list serves both pairs, then n = n′, the equalities agree, and the lower gaps have the same sizes.*
*Proof.* First let n or the equalities differ. Let t be the type of the point β over X; it does not occur over X′, by the argument in Lemma 3. Let c and c′ be the least elements of the two top gaps. The points ω^c and ω^{c′} have the same type u: the closed tuple is 0, ω^c, only ω^c is a value, and β + ω^c = ω^c. They are the least tuples of u. Take Θ = {t, u}. Over X the point β is below ω^c, so ω^c is not minimal, and u is not in T. Over X′ only u occurs, so ω^{c′} is minimal, and u is in T.
 Now let n and the equalities agree, and let the gap below c_j have exactly g elements in X and more in X′. Choose g + 1 elements e₀ < … < e_g of it in X′. Take m = g + 2, let t be the type of (ω^{e₀}, …, ω^{e_g}, β′) over X′, and u the type of (ω^{c_j}, …, ω^{c_j}, β), which is also that of (ω^{c′_j}, …, ω^{c′_j}, β′). A tuple of the type u is determined by β. The type t does not occur over X, since the closed tuple around it contains the beginnings of β and so shows in which gap the e's are. Take Θ = {t, u}. Over X only u occurs, so its tuple is minimal, and u is in T. Over X′ the tuple of u is the least one of its type and has a tuple of type t below it, so u is not in T. ∎

`Ref.no_common` (X = {2}, X′ = ω, one name) and `Ret.no_common_base` (β = 1 and β′ = ω over ω) are cases of Theorem 3: the lowest gaps have 0 and 2, and 0 and 1 elements.

## 4. What this says about "one β"

The list does not depend on the ordinal β as such, and not on its name. It depends on the number of terms of β, on which of them are equal, and on how many elements the well-order has below the least exponent and between neighbouring exponents. Infinite gaps count as equal, also if their order types differ.

## 5. Checks

* Official build of `RoadWeakBaseLokStd`: completed, 4177 jobs, no warnings in it. Axioms of its 9 declarations: propext, Classical.choice, Quot.sound. Kernel replay: accepted. No `sorry`.
* `scratch/gaps.py`: finite well-orders, all names with at most 3 terms for one point, at most 2 terms for two points; β with the equalities (1), (2), (1,1). "Infinite" gaps have 3 and 4 elements (4 and 5 for two points). In 106 cases: the same types occur if all gaps agree, each type has a least tuple, and the least tuples of two common types are in the same order, also with different top gaps. No exception (`gaps.log`).
* The test is not empty: for two points and different lower gaps the order differs (248 and 12 pairs of types, `neg.log`). For one point the four cases tried show no difference; there only types that occur on one side do harm.
* Theorem 3: the program finds the two types t, u in three examples.

## 6. Next target, suggested

Theorem 1 in Lean, with Lemmas 1 and 2: about 250 lines; the tools are there (`two_closedB`, `fctB_two`, `Lsn.lookB`, `closed_sup`, `srv_ini`). Before that a second reader for section 3, above all for Lemma 2 (i) and the claim in Theorem 1.

## 7. Suggested text

**ROADMAP-DETAILS.md**, "Strength of the level with one named map". Old:

> but in general not for two well-orders with the same β (`no_common`) [Lean, `RoadWeakBaseRef*`, second reader N:audit-combined-17, `lanes/main/agents-2026-12-23/restriction-fixed/NOTE.md`].

New:

> but in general not for two well-orders with the same name β (`no_common`) [Lean, `RoadWeakBaseRef*`, second reader N:audit-combined-17, `lanes/main/agents-2026-12-23/restriction-fixed/NOTE.md`]. When two pairs (well-order, β) have common lists is known under BΣ⁰₂: it is enough that both β have the same number of terms, equal terms at the same places, and that the well-orders have the same number of elements, or infinitely many, in each gap below the largest exponent; if β, β′ ≠ 0 and both well-orders go on above the largest exponent, this is also necessary. Pairs with the same patterns with a copy are a special case [hand, no second reader, `lanes/main/agents-2026-12-23/look-std/NOTE.md`].

**ROADMAP-DETAILS.md**, the same paragraph. Old:

> (`Lsn.lies_mul`, `lies_add`, `few_mul`, `few_add`) [Lean, second reader `audit-combined-21`, `lanes/main/agents-2026-12-23/list-names/NOTE.md`].

New:

> (`Lsn.lies_mul`, `lies_add`, `few_mul`, `few_add`) [Lean, second reader `audit-combined-21`, `lanes/main/agents-2026-12-23/list-names/NOTE.md`]. On ℕ "looks like" is `Same` of `rep S`, on the worlds with names (`Lok.lookM_true`, `Lok.lookB_true`) [Lean, no second reader, `lanes/main/agents-2026-12-23/look-std/NOTE.md`].

**lanes/main/weak-base/EXPOSITION.md**, "The restriction theorem". Old:

> in the example the name stands for two different ordinals.

New:

> in the example the name stands for two different ordinals. What counts is the number of terms of β, which of them are equal, and how many elements the well-order has below the least exponent of β and between neighbouring ones: if BΣ⁰₂ holds and these agree, one list serves *(hand, `look-std`, no second reader)*.

**lanes/main/agents-2026-12-23/list-names/NOTE.md**, point 6. Old:

> With `copM_true` and `datB_true` this should be routine *(hand)*.

New:

> With `copM_true` and `datB_true` this should be routine *(hand)*. (Added 24 December: done, `Lok.lookM_true`, `Lok.lookB_true`, `../look-std/NOTE.md`; the question of section 6 is answered there, too.)
