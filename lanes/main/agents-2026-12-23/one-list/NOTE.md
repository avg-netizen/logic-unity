# one-list: when one finite list serves two worlds (ξ ↦ β + ξ), in Lean

Agent: Claude Opus 5.6, 24 December 2026. Modules `RoadWeakBaseOnl{Map,Srv,Gap,Two,Std,Sen}` in `lean/LogicUnity/CrossRepo/`, namespace `WeakBase.Onl`. Before it: `look-std/NOTE.md`, section 3 (the proof on paper), and its second reading in `details-read`.

## 1. Errors, weak points, what is missing

1. **Two sentences now in the texts say slightly too much.** The page `weak-base/EXPOSITION.md` says "if BΣ⁰₂ holds and these agree, one list serves", and ROADMAP-DETAILS says that common lists are known "under BΣ⁰₂". What BΣ⁰₂ gives is that a list that serves the one pair serves the other. That there is a list at all is the restriction theorem, which for all β also needs WO(ω^(ω²)) (`reb_iff`). New texts in section 7.
2. **Theorem 3 of `look-std` asked for more than it needs.** Two points are enough, for all gaps at once; the paper took g + 2 points. Section 3.
3. **For one point the condition is not necessary** (question of the order). Proof on paper and a computation, not in Lean. Section 4.
4. Theorem 2 is proved under BΣ⁰₂, not under the weaker hypothesis "least copies exist over both pairs" of the paper.
5. `one_list_iff` assumes β, β′ ≠ 0 and nonempty top gaps. Only the part on the terms of β uses this (`terms_of_lists`); the part on the gaps does not, but it assumes that the terms agree, `SamT` (`gap_of_lists`). Both assume least copies over both pairs, `Wld`, which BΣ⁰₂ gives. What happens for the terms if a top gap is empty is not treated.
6. On ℕ (section 5) only worlds with names occur, and only orders with a rank function. `Lsn.lies_*` and `Lsn.few_*` also speak of linear orders that are not well-orders; this has no counterpart in `rep S`. For ξ ↦ β + ξ the level has one β, while `few_add` gives one list for all β together.
7. The new statements have had no second reader.

## 2. Step 0: `Lst.leastM_true`, `Lst.leastB_true`

Read: the module `RoadWeakBaseLstStd`, and the definitions `Omc.LeastM`, `LeastB`, `Level.LeastCopy`, `Omr.Nam`, `Res.Pts`. No error found. "Least" is at every place on both sides, and c ranges over all numbers; it is not assumed that c is closed. The hypothesis "the values of y are a copy of P" can be met for every closed tuple (`patM_of`, `patB_of`); the control in `scratch/Rd.lean` puts the two together. Axioms: the three standard ones. Kernel replay: exit 0. The two daggers on the weak-base page are off (commit 3ce240e).

## 3. The theorems

*World*: a well-order (D, L) and a name B over it, for β; n = len B terms b₀ ≥ b₁ ≥ …. `Srv D L B m Θ T` (from `RefDep`): the list T serves for the set Θ of types and m points. In every model of RCA₀; m, n, g may be nonstandard.

Definitions:
- `SamP` (OnlSrv:24): the same data have copies over both worlds, by closed tuples.
- `Wld` (OnlSrv:31): a well-order, a name over it, and each closed tuple has a least copy. Under BΣ⁰₂ the last part always holds (`lea_iff`).
- `Gp` (OnlGap:25): x lies in gap j if x < b_k for k < j and b_k < x for k ≥ j. Gap 0 is the top gap; for β = 0 it is the whole order. Between equal terms the gap is empty.
- `Many` (OnlGap:29): gap j has g elements: there is a strictly decreasing list of g of them.
- `SamT` (OnlGap:31): the same number of terms, and equal terms at the same places. `LowG` (OnlTwo:22): all gaps but gap 0 have the same sizes.
- `Com2` (OnlTwo:222): for each set Θ there is one list for two points that serves both worlds.

Theorems:
- **Theorem 1**: `srv_same` (OnlSrv:139): if the same patterns have copies, T serves the one world for Θ and m iff it serves the other. `srv_bsig2` (OnlSrv:142): so under BΣ⁰₂ for all well-orders and names.
- **Lemma 3**: `samP_iff` (OnlGap:225): the same patterns have copies iff the terms and all gaps agree. Here linear orders are enough. One direction at a time: `has_of_gaps` (OnlGap:131), `gaps_of_has` (OnlGap:215).
- **Theorem 2**: `srv_top` (OnlTwo:33): under BΣ⁰₂, if the terms and the lower gaps agree, a list for the world with the larger top gap serves the other.
- **Theorem 3, for two points**: `terms_of_lists` (OnlTwo:243), `gap_of_lists` (OnlTwo:255), `low_of_lists` (OnlTwo:297).
- **Together**: `one_list_iff` (OnlTwo:317): if the restriction theorem `RebB` holds in the model, β, β′ ≠ 0 and the top gaps are not empty, then `Com2` holds iff the terms and the lower gaps agree. `one_list_all` (OnlTwo:308): then there is one list for every m, not only for two points.
- As sentences that RCA₀ derives: `same_prv` (OnlSen:94) (from BΣ⁰₂), `gaps_prv` (OnlSen:96), `iff_prv` (OnlSen:98) (from BΣ⁰₂ and WO(ω^(ω²))).

**The proof of Theorem 1, as it is in Lean.** For a type t let s and s′ be its least tuples over the two worlds. Put β at the end: (s, β) and (s′, β′).
(a) (s, β) is again the least tuple of its type (`lea_snc` (OnlSrv:58)), because the type of (s, β) shows the type of s and that the last point is β (`typ_cut` (OnlMap:103)).
(b) So the exponents of (s, β) are *low*: if f < e, e occurs and f does not, there is a term b of β with f < b ≤ e (`low_of` (OnlMap:154)). Otherwise replace the least exponent above f by f.
(c) Two order-preserving correspondences between low sets that take each b_k to b′_k join to one (`Bij.join` (OnlMap:298)).
(d) Compare (s, β) with the least tuple of its type over the second world, and (s′, β′) with the least one of its type over the first; join them by (c). It follows that (s, β) and (s′, β′) correspond (`mate` (OnlSrv:68)).
(e) Join the correspondences of two types t, u: s_t ≤ s_u iff s′_t ≤ s′_u (`ord_iff` (OnlSrv:98)). The theorem follows.

**Two points for Theorem 3.** Let gap j + 1 have g elements e₀ > e₁ > … in the first world and not in the second. Take t = type of (ω^{e₀} + ω^{e₁} + …, β) and u = type of (ω^{b_j}, β). Because β is one of the points, the type t shows the gap of each e_i (`read` (OnlGap:188)), so t does not occur over the second world. Over the first, the tuple of type t lies below the only tuple of type u. So for Θ = {t, u} the type u is in every list for the second world and in none for the first.

### Where the paper proof was short or wrong

1. *Lemma 1 and the claim*: the paper took the least closed tuple around s_t, s_u and β, and needed that it is the least copy of itself, by counting members. This is right, but not needed: (s, β) for one type at a time is enough.
2. *Lemma 2*: right. In Lean the least counterexample is the least exponent, not the least index; it is needed in both worlds, so both have to be well-orders (or the sets finite, as on paper).
3. *Theorem 1, part (1)*: right; as the reader of `details-read` says, that the types in T occur is not a hypothesis and not needed.
4. *Lemma 3*: right. "Infinite" has to mean: g elements for each g of the model.
5. *Theorem 2 had a gap* (found by `details-read`): that the *first* g elements of the top gap exist, for nonstandard g, was not proved. Repair, as proposed there: take the least tuple of the type of (p, β′), where p lists any g elements of the top gap. It is low, so its first point lists the first g. The initial segment is then the set of all x that are not above every exponent of this tuple. The paper also used without saying so that a top gap without h elements, for some h, has a largest number g of elements; this is induction for a Σ⁰₁ formula, so it holds in RCA₀.
6. *Theorem 3*: right, but with more points than needed. "`Ref.no_common` and `Ret.no_common_base` are cases of Theorem 3" was too much: they have one point, and in the first the top gap of X = {2} is empty.

## 4. One point: the condition is not necessary (hand, with a computation)

**Theorem 4.** *Let BΣ⁰₂ hold, let the terms of β ≠ 0 and β′ agree, and let the lowest gap (below all terms) be infinite in both worlds. Let each other gap be empty in both worlds or in none. Then a list that serves the one world for* one *point and Θ serves the other.*

So a gap between two terms of β may have 1 element in the one world and 2 in the other. Example: β = ω^{ω+2} + ω^ω over the order ω + 3, and β′ = ω^{ω+3} + ω^ω over ω + 4. By Theorem 3 these two have no common lists for two points: the proof does not use that the top gaps are nonempty when the terms agree.

*Proof.* (1) The least closed set around a point p consists of the beginnings of names p⁰, p¹, …, where p⁰ = p and pⁱ = β + pⁱ⁺¹, as long as pⁱ ≥ β; then pⁱ⁺¹ is an end of pⁱ, and what is cut off is a beginning of β.
(2) Let p have an exponent that is neither a term of β nor in the lowest gap, and let e be the largest one. Then every pⁱ contains e: before the last e only terms of β occur besides e, and what is cut off consists of terms of β.
(3) Let q arise from p in this way: replace the exponents below e by elements of the lowest gap, in the same order, and e by any element of its gap. Then q has the type of p. Order and lengths are kept. The facts β + x = y and "y is a value" compare with the terms of β only the first exponent of some pⁱ, which is ≥ e, and otherwise the entries of y up to the first difference from β; this comes at e at the latest.
(4) So if p is the least point of its type, then p ≤ q for all such q. Hence e is the first element of its gap, and all smaller exponents of p lie in the lowest gap.
(5) Let X₀ consist of the lowest gap, the terms of β, and the first elements of the other gaps. (It is a set: by BΣ⁰₂ a tuple with one element from each nonempty gap has a least copy, and this is low.) By (4) every type of a point over X occurs over X₀, with the same least point; types do not change from X₀ to X (`Ref.typB_sub`). So the same lists serve X and X₀ for one point. The same holds for X′ and X₀′. By Lemma 3 and Theorem 1 the same lists serve X₀ and X₀′. ∎

What one point does show, by the proof of Theorem 3: the terms (if the top gaps are not empty; t = type of β, u = type of ω^c); the size of the lowest gap (β + ω^{e₀} + ω^{e₁} + … against β + ω^b, b the last term); and whether a middle gap is empty (ω^{b₀} + … + ω^{b_j} + ω^e against the same with b_j for e). If the lowest gap is finite, longer names also show sizes above it. I have no complete answer for one point.

*Computation* (`scratch/one.py`, output `one.log`): lowest gap at least as long as the names, middle gaps 1 against 2 or 3 elements: 7 pairs of worlds, up to 130 types, the same types and the same order of the least points in all. Middle gap 0 against 1: 49 against 60 types. The form of the least points in (4): 5 worlds, no exception. With a short lowest gap there are differences and exceptions, as expected.

## 5. `Lies` and `Few` on ℕ

For a family of worlds with names (`Omr.Sys S`), so for ω·ξ and for ξ ↦ β + ξ at once:
- `cop_dat` (OnlStd:41): if y names a copy of the pattern P and has the datum Q, the copies of P in the worlds with names are the points of the closed tuples with the datum Q.
- *Lies*: `lies_core` (OnlStd:61): "every closed tuple with the datum of y looks the same as y" iff "every copy of P is `Same`". For the two maps: `liesM_true` (OnlStd:129), `liesB_true` (OnlStd:139).
- *Few*: `few_core` (OnlStd:83): for n > 0, the data of closed n-tuples correspond one to one to the families of copies of patterns with n points, without the family that is empty in all worlds with names. `famN_eq` (OnlStd:33): these families are `Level.copyFam n`, restricted to the worlds with names. `few_fin` (OnlStd:111): the one set is finite iff the other is. For the two maps: `fewM_true` (OnlStd:151), `fewB_true` (OnlStd:153).

This was as routine as `look_core`.

## 6. Checks

Official build: 4200 jobs, no warning in the six modules (`scratch/build.log` is not committed). Axioms: 219 declarations, only `propext`, `Classical.choice`, `Quot.sound` (`Ax.log`). Kernel replay: 6 of 6, exit 0 (`kernel.log`). Controls (`Ctl.lean`): under BΣ⁰₂ every well-order with a name is a `Wld`; for β = ω^1 over {1} and over ω, `gap_of_lists` gives that there is no common list for two points.

## 7. Suggested text

(Corrected on 24 December 2026 after a finding of `details-rep`: texts 1 and 2 lacked hypotheses of `gap_of_lists`, `terms_of_lists` and `one_list_iff`. Text 1 is entered on the page in this form; in `ROADMAP-DETAILS.md` the version of `details-rep` stands in place of text 2.)

**1. `lanes/main/weak-base/EXPOSITION.md`**, old:

> What counts is the number of terms of β, which of them are equal, and how many elements the well-order has below the least exponent of β and between neighbouring ones: if BΣ⁰₂ holds and these agree, one list serves *(hand, `look-std`; second reader `details-read`)*.

new:

> What counts is the number of terms of β, which of them are equal, and how many elements the well-order has below the least exponent of β and between neighbouring ones. If the theorem holds in the model and these agree, there is one list for both, for every number of points [`Onl.one_list_all`†]. Conversely, if the theorem holds in the model, β, β′ ≠ 0, both well-orders go on above the largest exponent, and there is one list for both for *two* points and each Θ, these agree [`Onl.one_list_iff`†]. RCA₀ derives this from BΣ⁰₂ and WO(ω^(ω²)) [`Onl.iff_prv`†]. For one point it is not necessary: a gap between two exponents of β may have one element in the one well-order and two in the other *(hand, `one-list`)*.

**2. `ROADMAP-DETAILS.md`**, old:

> When two pairs (well-order, β) have common lists is known under BΣ⁰₂: it is enough that both β have the same number of terms, equal terms at the same places, and that the well-orders have the same number of elements, or infinitely many, in each gap below the largest exponent; if β, β′ ≠ 0 and both well-orders go on above the largest exponent, this is also necessary for common lists for all m of the model and all sets of types; for one fixed m this is not shown. Pairs with the same patterns with a copy are a special case [hand, second reader `lanes/main/agents-2026-12-23/details-read/NOTE.md`, four small gaps, no wrong step; `lanes/main/agents-2026-12-23/look-std/NOTE.md`].

new:

> When two pairs (well-order, β) have common lists is known. Say that they agree if both β have the same number of terms, equal terms at the same places, and the well-orders have the same number of elements, or infinitely many, in each gap below the largest exponent. Under BΣ⁰₂, if they agree, a list for the pair with more elements above the largest exponent serves the other one (`Onl.srv_top`); so if the restriction theorem holds in the model, there is one list for both, for every m and every set of types (`one_list_all`). Conversely, under BΣ⁰₂, let there be common lists for two points and all sets of types: if β, β′ ≠ 0 and both well-orders go on above the largest exponent, the terms agree (`terms_of_lists`), and if the terms agree, so do the gaps (`gap_of_lists`); both directions together: `one_list_iff`, if the restriction theorem holds in the model. Pairs over which the same patterns have copies are those that agree in all gaps, the top one included (`samP_iff`); under BΣ⁰₂ they have the same lists (`srv_bsig2`). As sentences that RCA₀ derives: `same_prv`, `gaps_prv`, `iff_prv` [Lean, `RoadWeakBaseOnl{Map,Srv,Gap,Two,Sen}`, no second reader yet; the first proof on paper has one, `lanes/main/agents-2026-12-23/details-read/NOTE.md`]. For one point agreement is not necessary: if the lowest gap is infinite in both, a gap between two exponents of β may have 1 element in the one and 2 in the other [hand; `lanes/main/agents-2026-12-23/one-list/NOTE.md`].

**3. `ROADMAP-DETAILS.md`**, old:

> On ℕ "looks like" is `Same` of `rep S`, on the worlds with names (`Lok.lookM_true`, `Lok.lookB_true`) [Lean, second reader for the statements `lanes/main/agents-2026-12-23/details-read/NOTE.md`, `lanes/main/agents-2026-12-23/look-std/NOTE.md`].

new:

> On ℕ "looks like" is `Same` of `rep S`, on the worlds with names (`Lok.lookM_true`, `Lok.lookB_true`) [Lean, second reader for the statements `lanes/main/agents-2026-12-23/details-read/NOTE.md`, `lanes/main/agents-2026-12-23/look-std/NOTE.md`]. There "the datum determines what closed tuples look like" is "the pattern determines what its copies look like" (`Onl.liesM_true`, `Onl.liesB_true`), and for n > 0 the data of closed n-tuples correspond one to one to the families of copies of patterns with n points that are not empty on these worlds (`Onl.fewM_true`, `Onl.fewB_true`) [Lean, no second reader yet; `lanes/main/agents-2026-12-23/one-list/NOTE.md`].

The dagger definition in line 5 of the weak-base page is needed again for the new names. If they are entered there, the axioms are in `one-list/scratch/Ax.log` (for all declarations at once) and `Ctl.log`.
