# disagree-many: how many small levels at κ disagree

Date 2026-12-23. Continues `../disagree-mixed/NOTE.md`. Modules in `lean/LogicUnity/CrossRepo/`: `RoadCrossRootMainCoitMny{Bound,Rec,Enum,Hull,Plus,Main,More,Exact}.lean` (namespace `MainCoitPart.Mny`), `RoadCrossRootMainCoitMnyPlain.lean` (statements), `RoadCrossRootMainCoitMnyPlainProof.lean`.
U is a normal measure on all subsets of a well-order Ω of type κ, V = `fam U` the family of its large sets, L[V] the union of the levels L_e[V]. μ is κ⁺ of L[V]: the least ordinal above κ onto which no function in L[V] maps κ (`plusL V κ`); κ < μ ≤ κ⁺.

**Answer: from U alone there is a family of small levels at κ, one for each ordinal i < μ, any two in disagreement and each in disagreement with V.** So there are always κ many, in particular uncountably many. The cofinality of μ plays no role.

## Open, weak, not treated

1. **κ⁺ many from U alone is open** if μ < κ⁺. The method cannot give it: in a family of this kind the sets y_i are different subsets of κ in L[V], and L[V] has at most |μ| of them (`family_card`). |μ| is κ or κ⁺, so for μ < κ⁺ the number is exactly κ.
   The bound is only for families with a linear order in which one set y_i ∈ L[V] serves against V and against all later W_j. For families in which the set depends on both i and j (inside L[V] or not) nothing is shown.
2. `disagree_full` (κ⁺ many) has the additional hypothesis μ = κ⁺. It follows from the former hypothesis "each relation on κ is in L[V]" (`plus_full`). That it is strictly weaker is not proved, and nothing is said on when it holds.
3. The W_i are chosen outside L[V], one for each i. No level and no y_i is named; the lengths d_i are not compared.
4. All theorems on families need a normal measure on all subsets of κ, so a measurable cardinal. Without that hypothesis: `PlusExists` (any V), `FamilyBound` (any family).
5. No second reader. That the definitions in the plain file are the intended ones must be read by a person. No comparison with the literature, no novelty claimed.

## Theorems [Lean]

| name | statement |
|---|---|
| `disagree_plus` | small levels L_{d i}[W i] at κ and sets y i for i < μ: each disagrees with V on y i (`Bad`); for i < j, y i is in both levels, in W i and not in W j (`Dgr`) |
| `disagree_card` | the same with index set Ω, so κ many |
| `disagree_cof` | λ many, λ the cofinality of μ (the statement asked for; weaker than `disagree_plus`) |
| `disagree_full` | κ⁺ many, if μ = κ⁺ |
| `plus_full` | if each S ⊆ κ × κ is in some L_e[V], then μ = κ⁺ |
| `subsets_card`, `family_card` | L[V] has at most \|μ\| subsets of κ; a family as in `disagree_plus`, over any linear order, has at most \|μ\| members |
| `plus_same` | μ is the same ordinal as `Bnd.plus V κ` in `../agree-bound` |
| `hull_level` | P in the hull, its elements of rank < κ, d the least long ordinal with P ∈ L_d[V]: all subsets of κ in L_d[V] are in the hull |
| `hull_list` | the subsets of κ in the hull are the rows of one R ⊆ κ × κ in L[V] |
| `fn_mem` | recursion inside a level: if N is definable over L_ν[V], ν a cardinal, with values in a lower L_β[V], then the initial parts of the sequence s i = N(s restricted to i) are in L_ν[V] |

Plain statements (`RoadCrossRootMainCoitMnyPlain`, definitions and statements only, imports only `RoadCrossRootMainPlainMix`), all proved: `PlusExists`, `DisagreePlusL`, `DisagreeKappa` (with ℵ₀ < |κ|), `DisagreeFull`, `RelationsEnough`, `FamilyBound`, `FamilyCard`.

## Proof

**Where the former argument stopped.** Given the y_j, j < i, one needs a list in L[V] of the sets κ \ y_j; then `disagree_list` gives W_i and y_i. The y_j were chosen outside L[V], so for i of cofinality ω such a list need not exist.

**The way around: do not list the y_j, but larger sets s_j that are chosen inside L[V] and bounded before the W_j are chosen.**
1. Fix a long level M = L_m[V], m a limit cardinal above κ⁺⁺⁺. For p ∈ M the hull of p is the set of the elements of M definable from κ, p and the elements of rank < κ. It is an elementary part of M.
   A formula with one tuple as parameter defines each of its elements, so the truth relation T of M gives a function in L[V] from κ onto its subsets of κ (`hull_sol`, `exists_enum`, `hull_list`).
2. s_i = the set of the subsets of κ in the hull of ⟨s_j : j < i⟩ and two constants. This recursion is definable over a level that contains T, so all initial parts are in L[V] (`fn_mem`). For i < μ they are in M (`fs_low`).
3. For i < μ all sets in the s_j, j < i, are rows of one relation R in L[V] (`seq_cover`): take a function h ∈ L[V] from κ onto i and the hull of (⟨s_j⟩, h). Each j is in it, so s_j, so a list of s_j, so its rows. By 1 this hull has a list.
   This is the only place where i < μ is needed; elsewhere i < κ⁺ is enough.
4. By elementarity a list S of V ∩ ⋃ s_j is in the hull for i (`seq_list`). Let P be the set of the traces used in `disagree_list`, with S. P is in the hull too, and its elements have rank < κ.
   `disagree_bound`: the set y on which some small W disagrees with V, all rows of S large, can be found in L_d[V], d the least long ordinal with P ∈ L_d[V]. By `hull_level` (condensation; P does not move) y is in the hull, so y_i ∈ s_i (`seq_step`).
5. For j < i the set κ \ y_j is in V and in s_j, so it is a row of S, so it is in W_i, and y_j is not.

**`plus_full`.** Let κ < i < κ⁺. A bijection outside L[V] gives a relation on κ of type i. If it is in L[V], the recursion of `fn_mem` gives its collapse there.

**`family_card`.** If y_i = y_j with i < j, then y_i ∈ W_j, but y_i ∉ W_j. All subsets of κ in L[V] are in L_μ[V] (`Bnd.small_plus` of `../agree-bound`), which has |μ| elements.

## Checks

Ten modules, official builds EXIT 0 (`scratch/build-summary.log`). Axioms: 206 declarations, only propext, Classical.choice, Quot.sound (`scratch/AxMny.lean`, `AxMny.log`). leanchecker: all ten modules, exit 0 (`scratch/kernel-summary.log`; `Plain` and `PlainProof` in the final version). No `sorry`, no `native_decide`. No existing module changed.

## Suggested text for ROADMAP.md

In place of "There are infinitely many such levels, pairwise in disagreement (`disagree_infinite`), and κ⁺ many if each relation on κ is in L[U] (`disagree_succ`)" and of "Open: uncountably many from U alone":
Let μ be κ⁺ of L[U]. From U alone there are |μ| many such levels, pairwise in disagreement (`disagree_plus`), so always κ many, uncountably many (`DisagreeKappa`), and κ⁺ many if μ = κ⁺ (`DisagreeFull`); this follows if each relation on κ is in L[U] (`RelationsEnough`). For families in which the i-th level disagrees with U and with all later levels on one set, |μ| is the largest number (`FamilyCard`) [Lean, not audited; `lanes/main/agents-2026-12-23/disagree-many/NOTE.md`]. Open: κ⁺ many if μ < κ⁺; then the i-th level cannot disagree with all later ones on one set y_i in L[U]; sets y_i outside L[U], and sets that depend on both levels, are not excluded.

## Next target

κ⁺ many if μ < κ⁺. [hand] By `first_common`, a small level that agrees with V on the common sets has V itself as its measure, so two such levels agree. So all but one class of the levels disagree with V on some z ∈ L[V], and since there are only κ many z, κ⁺ many levels would have to share one z.
So the first question is: **are there two small levels at κ, in disagreement, that both disagree with V on the same given set z?** The lists used here contain only sets of V, so the present method does not control z. The open question of `../agree-bound` (W of length ≥ μ that disagrees with V) is near to it.
