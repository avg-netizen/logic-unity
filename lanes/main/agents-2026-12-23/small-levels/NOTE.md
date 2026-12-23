# small-levels: countable levels L_d[W] with one normal measure

Date 2026-12-23. Lane `small-levels`. Modules `lean/LogicUnity/CrossRepo/RoadCrossRootMainCoitCtb{Elem,Col,Norm,Iter,Full,Def,Uniq,Unif,Example}.lean`, namespace `MainCoitPart`.
"V normal on κ at δ" is `NormalAt V κ δ`: a normal measure on κ for the sets and functions in L_δ[V]. Ample is the closure condition on δ of the earlier modules. `ofZ U` is the family of sets that belongs to a
normal measure U on **all** subsets of κ. "Elementary" means here: for all formulas in ∈ and the family (`EMap`).

## Assumed, open, weak

1. **Everything with well-founded iterates has a normal measure on all subsets of some set as its hypothesis** (`small_levels`, `full_ptw`, `names_theory`, `small_level_exists`), or the hypothesis that the iterates of
   (L_δ[V], ∈, V) are well-founded (`wf_down`). Without a hypothesis of this kind there is no example here. The statements are existence statements; there is no program in them.
2. **"No W' ⊇ W is normal on κ' at κ'⁺" is not proved in Lean.** [hand], and only for levels with names (section 2). For a general W nothing is decided. In Lean there is only `lev_extend`: what such a W' would look like.
3. **Two collapses with the same κ' are not compared in Lean** beyond the cases of section 4. The comparison for levels with names is [hand] and has had no second reader. For general levels the image of the generators is what is missing.
4. The step to d ample uses more than "δ ample": `LongC κ δ`, the members of `fixC κ` are unbounded in δ. Limit cardinals above κ have it (`long_card`). For an ample δ without it the collapse, its normality and the names are proved, but not that d is ample, so not the iterates.
5. κ' is not chosen: nothing is proved about which countable ordinals occur as κ'.
6. The passage of the full theory to the iterate needs cof δ ≠ cof κ and δ a cardinal (`names_theory`).

## 1. The collapse [Lean]

- `exists_hull`: δ ≥ ω a limit, P ⊆ L_δ[V] countable: there is a countable X ⊇ P, X elementary in (L_δ[V], ∈, V) for all formulas. The witnesses are for all formulas, not only bounded ones.
- `condensation_move`: δ ample, κ < δ, κ ∈ X. The collapse of X is L_d[W], W the image of V, κ' ≤ κ the image of κ, κ' < d ≤ δ, d a limit; an isomorphism for ∈ and the family. κ ⊆ X is not needed.
- `normal_iff`: at limits δ > κ, "V is normal on κ" is one formula with the parameter κ. So `EMap.normal`: W is normal on κ' at d. A closed limit is enough for this step. Ample is used only to recognise the levels (`exists_levF`).
- `exists_level`: all this in one statement, as a countable d and an elementary J : L_d[W] → L_δ[V] with J κ' = κ and P in the range.

## 2. W is not a normal measure on all subsets

- `not_countable` [Lean]: there is no normal measure on all subsets of a countable set. κ' is countable.
- `empty_inter` [Lean]: more exactly, countably many elements of W have empty intersection. So W is not contained in any countably complete filter without ∅, on any set.
- `lev_extend` [Lean]: let W ⊆ W', W normal at d, W' normal on the same κ' at a limit e ≥ d, e > κ'. Then L_a[W] = L_a[W'] for a ≤ d and W, W' agree on L_d[W].
- [hand] If each element of L_d[W] is definable over it from a finite tuple (the levels of section 5), **no** W' ⊇ W is normal on κ' at κ'⁺, nor at any limit e ≥ d + ω·2. By `lev_extend` L_d[W] = L_d[W'];
  its truth relation is definable over L_{d+ω}[W'], so it is in L_{d+ω·2}[W'], hence a map from ω onto κ', and no normal measure at e allows that. For Lean a truth predicate for set structures inside the levels is missing.
- For other W: such a W' would be normal at all levels (`normal_up`). It is not proved that it exists or that it does not.

## 3. Iterates [Lean]

- `exists_into`: for J as in section 1, both lengths ample, and every linear order I, the iterate of L_d[W] along I has a map into the iterate of L_δ[V] along I. It keeps ∈, the family and bounded formulas; constants go by J, points to points.
- `wf_down`: so if the iterate of L_δ[V] along I is well-founded, the one of L_d[W] is.
- `small_levels`: U a normal measure on all subsets of κ, δ with `LongC`, P ⊆ L_δ[U] countable. There are W, κ', d countable, J elementary, J κ' = κ, P in the range, d ample, W normal on κ' at d, and all iterates along well-orders are well-founded.
- **`small_level_exists`: the only hypothesis is that some well-order has a normal measure on all its subsets.** Conclusion: W, κ' < d countable, d ample, W normal on κ' at d, all iterates along well-orders well-founded, each element of
  L_d[W] definable, no normal measure on all subsets of κ', countably many elements of W with empty intersection. So the theorems with the hypothesis "normal at δ, iterates well-founded" have a case with δ < κ⁺ that is no trace.

## 4. Comparison

- `compare_countable` [Lean]: U normal on all subsets of κ = θ, a cardinal. L_d[W] countable, W normal at an ample d, stage θ well-founded. Then **the iterate of length κ of L_d[W] is (L_E[U], ∈, U)**, E ample, κ < E < κ⁺.
  L_d[W] is iterated κ times, L_δ[U] not at all. For δ ≥ κ⁺ the first is the initial part.
- Fewer steps are not enough: at a stage a < θ the image of κ' is still below θ (`kap_theta`, earlier module).
- So two such levels always end in levels L_E[U], L_E'[U] of one hierarchy: after κ steps one is an initial part of the other. This says nothing yet about the levels before the iteration.
- `emap_part`, `emap_same` [Lean]: two collapses into the same L_δ[V]. If the ranges are contained, there is an elementary map between the levels and d ≤ d'; if the ranges are equal, the levels are.
- `ptw_unique` [Lean]: two levels at limits, each with names, with the same theory, are the same: d = d', L_d[W] = L_d'[W'], and W, W' agree there. `names_same`: so also if both have elementary maps into the same level.
- `unif_down`, `names_theory` [Lean]: choice of witnesses (`Unif`) goes down along J. So for a limit cardinal δ > κ with cof δ ≠ cof κ the map L_d[W] → L_E[U] is elementary for all formulas, and (L_E[U], ∈, U), E < κ⁺, has the same true sentences as (L_δ[U], ∈, U).
- [hand] Let L_d[W], L_d'[W'] have the same κ', full elementarity into L_E[U], L_E'[U], and let L_d[W] have names. Then not E < E': the theory of L_E[U] would be a subset of ω in L_E'[U], so in L_d'[W'] (no new subsets of κ'), which
  could build L_d[W] from it as a countable set, and κ' would be countable there. If E = E' the levels are equal. So **two levels with names and the same κ' are the same**.
- For general levels with the same κ': neither a proof nor a counterexample. `same_of_gen` needs that corresponding generators have the same image in the common stage; for names over ∅ this is automatic, for a parameter p it is not.

## 5. Names

- `exists_ptw` [Lean]: V normal on κ at an ample δ, p a finite tuple in L_δ[V]. The elements of L_δ[V] that are definable from p are an elementary part, and its collapse L_d[W] is countable and has each element definable from q, where J q = p (`Ptw`).
  No well-order of the levels was assumed: one formula names each element by four ordinals (`exists_nm`).
- `ptw_into`: such a level has an elementary map into every level at a limit with the same theory, and is not longer.
- `full_ptw`: for each δ with `LongC` and U on all subsets of κ there is exactly one level with names and the theory of (L_δ[U], ∈, U).
- `ptw_mem` [Lean]: for x, y with definitions φ, ψ, "x ∈ y" is one sentence of the theory. [hand] So the level has a presentation on numbers of formulas that is computable from the theory: take the φ with "exactly one y with φ" in the theory; equality, ∈
  and the family are read from the theory. Nothing is said about how complicated the theory is, and no statement on consistency strength is made.

## Sources, and what I read of them

- Jech, *Set Theory*, 3rd ed., public copies of chapters 13 and 19: Lemmas 13.17, 13.23, 13.24, Theorem 13.22; Lemma 19.2 and the text before Lemma 19.16.
- Steel, *An Outline of Inner Model Theory*: Definitions 2.15–2.17, Lemma 2.23, the start of section 5. Proofs not checked.
- Not read: Kunen 1970, Gaifman, Kanamori, Dodd–Jensen, Silver. Countable iterable levels with one measure are well known in that literature; no novelty is claimed, only the formal proofs.

## Checks

Nine modules, official builds all EXIT 0 (`scratch/build-summary.log`). Axioms: 160 declarations, only propext, Classical.choice, Quot.sound (`scratch/axiom-summary.log`).
Kernel replay: `scratch/replay-summary.log`. No `sorry`, no `native_decide`. No second reader.

## Suggested text for ROADMAP.md

Small levels, one measure [Lean, not audited]. If some well-order has a normal measure on all its subsets, there are countable κ' < d and W, normal on κ' for L_d[W], d ample, with well-founded iterates along all well-orders, and W is not the
trace of a normal measure on all subsets of κ' (`small_level_exists`). It is the collapse of a countable elementary part of L_δ[U] (`condensation_move`, `wf_down`). Its iterate of length κ is a level L_E[U], κ < E < κ⁺ (`compare_countable`).
The level can be taken with each element definable; then it is determined by its theory (`ptw_unique`, `full_ptw`). Open: two such levels with the same κ' in general; that no W' ⊇ W is normal at κ'⁺ is [hand], for levels with names.
