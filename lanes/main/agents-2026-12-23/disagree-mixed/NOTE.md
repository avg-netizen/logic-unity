# disagree-mixed: small levels at κ itself, and the measure

Date 2026-12-23. Lane `disagree-mixed`, continues `../disagree-plain/NOTE.md`. Modules in `lean/LogicUnity/CrossRepo/`: `RoadCrossRootMainCoitMix{Lim,Up,Lev,Rel,Two,Kap}.lean` (namespace `MainCoitPart.Mix`), `RoadCrossRootMainPlainMix.lean` (statements), `RoadCrossRootMainPlainMixProof.lean`.
U is a normal measure on all subsets of a well-order Ω of type κ, V = `fam U` the family of its large sets. Small level at ξ (`SmL W ξ d`): ξ < d, |d| ≤ |ξ|, ω^d = d, W normal on ξ at d, all iterates of (L_d[W], ∈, W) along well-orders well-founded.

**Answer to the main question: there is disagreement at κ itself, for each normal measure on κ.**

## Open, weak, not treated

1. The proof is by contradiction, then a limit. No level and no set y is named.
2. **"κ⁺ many" is proved only under an additional assumption**: each relation on κ is in L[V] (`disagree_succ`). From U alone only infinitely many are proved. Section 2 says what is missing.
3. "Any two disagree" in `disagree_infinite` means: for m < n the set y_m is in both levels, large for W_m and not for W_n. The lengths d_n are not compared, and nothing is said on the order in which the levels split.
4. The question on the first difference (β = β' or not) is only stated (section 4).
5. No second reader. That the definitions in the plain files are the intended ones must be read by a person.

## 1. Disagreement at κ [Lean]

- **`disagree_measure`: there are a small level L_d[W] at κ and a set y in L_d[W] and in L_d[V] with y ∈ W and y ∉ V.** Hypothesis: U only. The other way round: κ \ y is in both levels, in V and not in W (`Bad.compl`).
- `disagree_kap`: two small levels at κ disagree with each other.
- Mixed case d < κ⁺ ≤ d': plain `DisagreeMixed`. If κ has a normal measure for all sets, and V is a normal measure on κ for some L_d'[V], d' ≥ κ⁺, then some small level at κ disagrees with V. So in `AgreeFromPlus` it is not enough that one length is at least κ⁺.
- Your hint (b) is right, and proved: `first_common`. If W and V differ on a set of L_d[W], they differ on a set that is in L_d[V] too.

**Your hint (a) works.** The property of the ξ < κ comes back to κ by a limit, without an ultrapower of the universe.
- `exists_lim`: for almost all ξ let a small level L_{d ξ}[W ξ] at ξ be given, with the additional condition `LongC` (so d ξ is a limit of ordinals e > ξ with ω^e = e; the levels of `levels_disagree_ae` have it, and the limit has it again). Then there is a small level L_d'[W'] at κ, their limit: if t ξ ⊆ ξ is in L_{d ξ}[W ξ] for almost all ξ, then y = {b < κ : b ∈ t ξ for almost all ξ} is in L_d'[W'], and y ∈ W' iff t ξ ∈ W ξ for almost all ξ.
- Proof. L_{d ξ}[W ξ] has at most |ξ| elements, so its elements are listed by the points below ξ (`exists_list`). A choice of one element for each ξ is then a function with values below ξ, so it is constant almost everywhere.
  So each point a of Ω names an element of the limit (`rep`), and there are at most κ elements. The theorem of Łoś holds for these names (`los`). One formula recognizes levels, so the limit is a level (`lim_level`).
  Almost all of the given levels are mapped elementarily into it (`lim_map`). A countable set of elements of the limit is in the range of one such map, so a descending sequence in an iterate of the limit would give one in an iterate of a given level (`wf_up`).
- Apply this to the two levels and the set y_ξ from `levels_disagree_ae`. The two limits disagree on the limit of the y_ξ. One of them disagrees with V.

[hand] Why it must be so, in the special case that all sets are in L[U]: if all small levels at κ in the ultrapower M of the universe by U agreed, then they would define in M the measure U on all subsets of κ, but U is not in M.

## 2. How many

- **For each normal measure on κ?** Yes, `disagree_measure` has no other hypothesis. [hand] One pair W, W' from `disagree_kap` serves for all normal measures on κ: y is in W and not in W', so each measure differs from one of the two on y; then use `first_common`.
- **`disagree_infinite` [Lean]: there are infinitely many small levels at κ, any two of which disagree, and each disagrees with V.** Hypothesis: U only.
- `disagree_list` [Lean] is the reason: **no list in L[V] of κ sets of V decides the measure.** If S ∈ L[V] and all rows S_a = {z : (a, z) ∈ S}, a < κ, are in V, then some small level at κ contains all rows as large sets and disagrees with V.
  The proof repeats the argument for `levels_disagree_ae` with S inside the parameter, and with the formula "each row of S is large, and I am not true" (`no_agr_rel`, `disagree_rel`); then the limit. For `disagree_infinite`, take as list the complements of the sets y found before.
- `disagree_succ` [Lean]: **κ⁺ many**, if each S ⊆ κ × κ is in some L_e[V].
- `disagree_many` [Lean]: over any well-order I, if for each i ∈ I every family (t_j), j < i, of sets of V in L[V] is contained in one list S as above.
- [hand] Let λ be the cofinality of the ordinal κ⁺ of L[V]. Then there are λ many: fewer than λ sets of V in L[V] are all in one L_e[V], where e is below κ⁺ of L[V], and L[V] has a list of L_e[V] ∩ V of length κ. If κ⁺ of L[V] is κ⁺, these are κ⁺ many. If λ = ω, this gives only `disagree_infinite`; whether there are always uncountably many I do not know.

## 3. Plain statements [Lean]

`RoadCrossRootMainPlainMix.lean` contains definitions and statements only; it imports `RoadCrossRootMainPlainDis`, so a reader needs three files. `Differ κ V' d y V`: L_d[V'] is a small level at κ, y ∈ L_d[V'], y ∈ L_d[V], y ∈ V', y ∉ V.
Statements: `DisagreeAt`, `DisagreeWithMeasure`, `DisagreeMixed`, `DisagreeInfinite`, `DisagreeOverList`, `DisagreePlusMany`. All are proved in `RoadCrossRootMainPlainMixProof.lean` (`disagree_at`, `disagree_with_measure`, `disagree_mixed`, `disagree_infinite`, `disagree_over_list`, `disagree_plus_many`).

## 4. The first difference: statement only

Let L_d[W], L_d'[W'] be small levels at ξ that disagree. b is the least ordinal such that W and W' disagree on a set that is definable, with parameters, over Q = L_b[W] = L_b[W']. θ > d, d' is regular, C the filter of the closed unbounded subsets of θ, J and J' the maps into the iterates of length θ, J(Q) = L_β[C], J'(Q) = L_β'[C].
**Question: is always β ≠ β'?** By `first_differ_ord` (../disagree-plain) yes, if some set on which they disagree is definable over Q from ordinals ≤ ξ. Not examined further here. By section 1 the question can be asked with ξ = κ as well.

## Sources

No new source read. The arguments were found here and not compared with the literature. No novelty is claimed, and no statement on consistency strength is made.

## Checks

Eight modules, official builds EXIT 0 (`scratch/build-summary.log`). Axioms: 93 declarations, only propext, Classical.choice, Quot.sound (`scratch/axiom-summary.log`). Kernel replay: all eight modules, four groups, EXIT 0 (`scratch/replay-summary.log`). No `sorry`, no `native_decide`. No existing module changed. No second reader.

## Suggested text for ROADMAP.md

Small levels disagree at κ itself [Lean, not audited]. If U is a normal measure on all subsets of κ, there are a level L_d[W] with d < κ⁺, W normal on κ, with well-founded iterates, and a set y in L_d[W] and L_d[U] with y ∈ W and y ∉ U (`disagree_measure`). So it is not enough for agreement that one length is at least κ⁺ (`DisagreeMixed`).
There are infinitely many such levels, pairwise in disagreement (`disagree_infinite`), and κ⁺ many if each relation on κ is in L[U] (`disagree_succ`). No list in L[U] of κ large sets decides the measure (`disagree_list`). Plain statements: `RoadCrossRootMainPlainMix`. Open: uncountably many from U alone; whether β ≠ β' at the first difference.

## Possible sentence for EXPOSITION.md, "Small levels" (not entered)

The same happens at κ itself: some L_d[W] with κ < d < κ⁺, normal on κ and with well-founded iterates, disagrees with U on a set in L_d[W] and L_d[U] [`disagree_measure`†].
