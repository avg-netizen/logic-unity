# full-elementary: Łoś's theorem beyond bounded formulas, one measure

Date 2026-12-23. Lane `full-elementary`. Modules `lean/LogicUnity/CrossRepo/RoadCrossRootMainCoitElem{Los,Refl,Cert,Enum,Fail}.lean`, namespace `MainCoitPart`
(the last three in `MainCoitPart.Cert`). M = (L_δ[V], ∈, V), M_I = its iterate along the linear order I. "Function in M": a function κⁿ → M that is an element of M.

## Weak points and what is open

1. The exact condition (`Unif`) is a condition on M and on the measure ("almost all s"), not on the ordinal δ alone. For δ alone there are only two results: regular δ > κ is
   enough, and δ = `supC κ` is not. There is no description of all δ for which the maps are elementary.
2. Regularity is not claimed to be necessary. [hand, not checked] For δ a singular cardinal above κ whose cofinality is not κ, `Unif` should hold too. The argument uses
   that subsets of L_β[V] in L[V] appear before the next cardinal (condensation). This is not in the library. `Refl` is then false for some such δ, so `Refl` is only sufficient.
3. The counterexample is one δ for each κ, the supremum of the first κ members of a class of ample ordinals above κ. Nothing is proved for other δ of cofinality κ.
4. `exists_bad` speaks of all V that are normal for L_δ[V]. `bad_measure` has a normal measure on all subsets of κ as a hypothesis, as everywhere in this family.
5. `Refl` is stated for two formulas at a time, because the proof needs φ and ∃y φ at the same level.
6. All statements are about truth in structures, formula by formula. M_I need not be well-founded in `los_all_iff`, `map_elem` and `sent_false`.

## 1. For which formulas and which δ [Lean]

- `los_all_iff`: for each I, Łoś's theorem along I for **all** formulas in ∈ and V (`LosAll`) is equivalent to `Unif`: whenever for almost all s some y in M satisfies
  φ(F(s), y), a function G in M gives such a y for almost all s. That the truth sets are decided is not a separate condition; it follows (`Unif.dich`).
- `unif_of_fin`: it is enough to ask this for functions of finitely many ordinals below κ. Then it holds along every linear order.
- `Refl.unif`, `Refl.los`: it holds if M reflects: for any two formulas there are b < δ, as large as wanted, such that L_b[V] and L_δ[V] agree on them.
  Then the choice is good for all s, not only for almost all (`Refl.skolem`).
- `refl_regular`: L_θ[V] reflects for each regular uncountable θ and every class V. So Łoś's theorem holds for all formulas if δ is a regular cardinal (`regular_los`).
  (δ > κ holds by the setting.)

## 2. The maps [Lean]

- `map_elem`, `cst_elem`: under `Unif` the maps M_I → M_J and M → M_I are elementary for all formulas in ∈ and V.
- `pi_elem`: the same for the maps N_a → N_b between the well-founded stages.
- `regular_map`, `regular_pi`: for regular δ without further condition. `measure_pi`: for a normal measure on all subsets of κ and regular δ, all stages along each well-order
  are well-founded and all maps between them are elementary.

## 3. Where it fails [Lean]

- `supC κ`: the supremum of the first κ ordinals e > κ that are closed limits of closed ordinals and are closed under the enumeration of all closed limits of closed ordinals.
  It is ample (`supC_ample`) and does not depend on V.
- `badF`: one bounded formula Φ(k, α, w), the same for all κ and V: w is transitive and has a strictly increasing function from α into this class, with certificates.
- `sent_true`, `sent_false`: for δ = supC κ the sentence **∀α ∈ κ ∃w Φ(κ, α, w)** is true in M, and at the image of κ it is false in M_I for every I that is not empty.
  So M → M_I is not elementary (`cst_not_elem`), nor is N_a → N_b for the first stage a and any later b (`pi_not_elem`).
- `los_fails`: Łoś's theorem fails already for ∃w Φ: for all s there is a w in M with Φ(κ, s_i, w), but no w in M_I with Φ(κ_I, κ_i, w). `not_unif`.
- So the known results are sharp for ample δ in general. Łoś's theorem holds for bounded formulas and not for one unbounded ∃. The maps keep one unbounded ∃ (`map_sigma`), but not a bounded ∀
  before it.
- Reason: a function in M has its values in one level below δ, and the least level with a witness for α grows with α up to δ, in κ steps.
- `clX_lev`, `ClX.closed`: "closed ordinal" has a certificate that is right in every transitive set. `enum_mem`: enumerations of definable classes of limit ordinals lie in the
  levels just above their values. Both may be of use elsewhere.

## Checks

Official builds `scratch/build1.log` (3734 jobs) and `scratch/build2.log` (3737 jobs), both EXIT 0. `scratch/Ax.lean`, `scratch/Ax.log`: 23 theorems, only propext, Classical.choice,
Quot.sound. No `sorry`, no `native_decide`.

## Suggested text for ROADMAP.md

One measure, all formulas [Lean, not audited]. Łoś's theorem for the iterates of L_δ[V] holds for all formulas in ∈ and V iff witnesses can be chosen, for almost all arguments, by functions in
L_δ[V] (`los_all_iff`). This holds for regular δ (`regular_los`), and then all maps between the iterates and between the well-founded stages are elementary (`regular_map`, `regular_pi`).
It is not true for all ample δ: for every κ there is an ample δ > κ, the same for all V, such that ∀α ∈ κ ∃w Φ with one bounded Φ is true in L_δ[V] and false in every proper iterate (`sent_true`,
`sent_false`). Open: a description of all δ for which the maps are elementary.
