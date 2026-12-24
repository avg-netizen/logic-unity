# card-los: does Łoś's theorem ever fail at a cardinal?

One measure. M = (L_δ[V], ∈, V), V normal at δ, κ < δ, M_I = the iterate along I, with functions that are elements of M. "Łoś at δ" = Łoś's theorem for all formulas in ∈ and V.
Known before (`condensation/NOTE.md`): for a cardinal δ > κ Łoś holds at δ iff no nondecreasing unbounded function κ → δ is definable over M with parameters (`card_unif_iff`).

Grades: [Lean] = in the library, official build; [hand] = argument on paper only; [source] = from the literature; [open].

## Weak or missing

1. **No example from "V normal on all subsets of κ" alone.** The failure at a cardinal is proved under one more condition: L_δ[V] is correct about cardinals on a final part of δ.
   The condition cannot simply be left out: `reg_los` [Lean] says that Łoś holds at δ when no level L_E[V] has a nondecreasing unbounded function κ → δ, for example when δ is regular in L[V].
   So whether a failing cardinal exists depends on the universe, not on κ and V restricted to κ. The side "in some universes there is none" is [source], quoted indirectly (section 4), not in Lean.
2. **No criterion for fixed points.** `type_iff` is exact when the cardinals of L_δ[V] above some β₀ < δ have an order type τ < δ. If the order type is δ itself, only the general criterion is
   left, and both cases look possible: Łoś can hold there (`sing_los`, under a hypothesis on θ), and [hand] it fails for example at the limit of the first κ fixed points above κ, if L_δ[V] is
   correct about them (`dm_enum` with D = the fixed points).
3. `sing_los` needs a regular limit cardinal θ > κ. Without such a θ I have no singular cardinal of the cofinality of κ, in a universe where every set is in some L_d[V], where Łoś holds. [open]
4. `later_elem` and `one_step` assume that the first iterate M_1 is well-founded. For a normal measure on all subsets of κ this is proved (`ofZ_wf`), and `measure_first` has no such hypothesis.
5. "After the first step" is proved for cardinals δ only. At other levels (the δ of `exists_bad`) nothing new is said.
6. The formula that fails is given as "one of the instances of two sentences about the definition χ" (`cofK_formula` is an existence statement); I did not count its quantifiers.

## 1. The conditional theorem [Lean]

* `card_cofK`: if the cardinals of L_δ[V] above β₀ have order type κ and are unbounded in δ, their enumeration is definable over M, so Łoś fails at δ.
* `aleph_cofK`, `aleph_fails`: δ = ℵ_{α+κ}, and each cardinal of L_δ[V] between ℵ_α and δ is a cardinal (`Correct V δ ℵ_α`). Then Łoś fails along every I ≠ ∅, and M → M_I is not elementary.
  This is the coordinator's idea with "the κ-th cardinal above ℵ_α". Only a final part of the cardinals is needed. [hand] It is enough that successor cardinals between ℵ_α and δ are computed correctly.
* `type_iff`: δ > κ a cardinal; the cardinals of L_δ[V] above β₀ are unbounded, of order type τ < δ. **Łoś fails at δ iff L_δ[V] has a nondecreasing unbounded function κ → τ.** So with τ = κ it fails;
  with τ < κ it holds (`low_type`).
* `dm_enum`, `otp_iff`: the same for any definable unbounded D ⊆ δ in place of the cardinals.

## 2. Without the condition

* `next_iff` [Lean]: for a cardinal δ, Łoś fails at δ iff L_{δ+1}[V] has the graph of a nondecreasing unbounded function κ → δ. That is the exact obstacle: one more level must see the cofinality.
* `reg_los` [Lean]: if no level L_E[V] has such a function, Łoś holds at δ and all maps are elementary.
* `correct_all`, `inner_fails` [Lean]: **if every set is in some L_d[V]**, the condition of 1 holds at each cardinal, and Łoś fails at ℵ_{α+κ} for each α ≥ κ. So there are failing cardinals above each ordinal.

* `sing_refl`, `sing_los` [Lean]: **the cofinality alone does not decide it.** Let θ > κ be a regular limit cardinal, V normal on κ at all levels. Then there is a cardinal δ, κ < δ < θ, the
  limit of an increasing sequence of length κ, where L_δ[V] reflects every formula. There Łoś holds for all formulas along every order, and all maps M → M_I are elementary. (δ is a limit of
  levels L_d[V] that agree with L_θ[V] on every formula. If the sequence were definable with parameters, its values would be bounded by the first such level that contains the parameters.)

So the answer to "does it ever fail at a cardinal": yes, for example in a universe where every set is in some L_d[V]; no in a universe where every cardinal above κ is regular in L[V].

## 3. The maps at such a δ [Lean]

* `cst_elem_iff`: δ with `Acc` (each cardinal > κ). M → M_I, I ≠ ∅, is elementary iff Łoś holds at δ. So the two fail together (`cofK_not_elem`).
* Which formula: let χ(p, ξ, η) define h : κ → δ. In M: "for each ξ < κ there is η with χ" and "the values of χ do not decrease". The image of one of these two or of an instance χ(p, ξ, h(ξ)) fails in M_I:
  otherwise the value at a point κ_i would be above all images of ordinals < δ, but M is cofinal in M_I (`cofK_formula`).
* **After the first step all maps are elementary.** For a cardinal δ > κ with M_1 (one point) well-founded:
  * `stage_height`: if Łoś fails at δ, δ is a limit cardinal and M_1 has height δ again.
  * `tr_ult`: truth in M_1 is definable over M, for each formula, by codes for the elements of M_1. No Łoś theorem is used.
  * `ult_no`, `stage_no`: no nondecreasing unbounded function κ_1 → δ is definable over M_1. A diagonal argument: for ξ < κ choose f_ξ in M with the value at [f_ξ] above j(h(ξ)), then g ∈ M with
    [f_ξ] < [g] < κ_1 for all ξ < κ; the value at [g] is above all j(h(ξ)), which are unbounded.
  * `later_los`: so Łoś holds for all formulas over M_1, along each order.
  * `later_elem`: the maps M_{1+a} → M_{1+b}, a ≤ b in a well-order, are elementary for all formulas. This holds at each cardinal δ > κ.
  * `one_step`: if Łoś fails at δ, no M → M_J (J ≠ ∅) is elementary, and all maps after the first step are.
* `measure_first`: a normal measure U on κ, every set in some L_d[U], α ≥ κ, δ = ℵ_{α+κ}: all iterates are well-founded, the maps from M are not elementary, all later ones are.
* `stage_elem_iff`: for any well-founded stage with `Acc`: the map to a later stage is elementary iff no such function is definable over the stage.

## 4. Sources for "no failing cardinal in some universes" [source]

Wanted: if 0† exists, each uncountable cardinal above κ is regular in L[U]. I did not find this sentence itself in a text that I could open; the book references (Kanamori §21, Jech ch. 35) I did not read.
Read by me:
* arXiv 2107.01580, Theorem 4.8 and its proof: a reflection principle for the structures (L_β[U], ∈, γ), γ < β uncountable cardinals, is equivalent to the existence of 0†, "by using well-known facts about 0† due to Solovay".
* arXiv 2007.10766, Prop. 6.9: under 0† there is a club class of indiscernibles for L[U].
* arXiv 2504.15675, Lemma 4.2: the covering alternative for L[U] (0†, or covering for L[U], or for L[U] with a Prikry sequence), quoted there from Jech, Theorem 35.16.

I use this only as an explanation of point 1 of "Weak or missing". No statement on consistency strength is made here, and no claim of novelty.

## 5. Modules and checks

`lean/LogicUnity/CrossRepo/RoadCrossRootMainCoitCrd{Enum,Elem,Card,Hold,Ult,Diag,Later,Stage,Refl}.lean`; copies in `scratch/`. New files only.
Checks: official builds `scratch/build1.log`, `build2.log`, `build3.log` (EXIT 0). Axioms of all 84 declarations: only propext, Classical.choice, Quot.sound (`axiom-summary.log`).
Kernel replay with leanchecker of all nine modules: EXIT 0 (`replay1.log`, `replay2.log`, `replay3.log`). No `sorry`, no `native_decide`. No second reader yet.

## 6. Suggested text for ROADMAP.md, row ONE MEASURE (a)

Replace "whether it ever fails at a cardinal is open" by:

> At a cardinal δ > κ it fails exactly if L_{δ+1}[V] has a nondecreasing unbounded function κ → δ (`next_iff`). It fails at δ = ℵ_{α+κ} if L_δ[V] is correct about the cardinals between ℵ_α and δ (`aleph_fails`), so
> at ℵ_{α+κ}, α ≥ κ, if every set is in some L_d[V] (`inner_fails`); it holds if δ is regular in L[V] (`reg_los`). When it fails, M → M_J is not elementary for any J ≠ ∅, but all maps M_{1+a} → M_{1+b} are
> (`one_step`, M_1 well-founded). The cofinality of δ does not decide it: below a regular limit cardinal θ > κ there is a δ that is the limit of a κ-sequence where it holds (`sing_los`). [Lean].
> Open: a criterion for cardinals δ that are the δ-th cardinal of L_δ[V]; an example from V normal on all subsets of κ alone depends on the universe [source, indirect].
