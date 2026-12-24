import LogicUnity.CrossRepo.RoadCrossRootMainPlainDis

/-!
# One measure: small levels at κ itself, and the measure

Definitions and statements only, no proofs. The file uses `RoadCrossRootMainPlainDis` (definitions, `SmallAt`, `Disagree`) and nothing else of the project. The statements are proved in
`RoadCrossRootMainPlainMixProof`.

V is a normal measure on κ for all sets and functions (`NormalAll V κ`). A small level at κ is a level L_d[V'] with κ < d, |d| ≤ |κ|, ω^d = d, V' a normal measure on κ for its sets and functions,
and well-founded iterates along well-orders (`SmallAt V' κ d`). Does it agree with V on the sets that are in both?

* `Differ V' d y V`: L_d[V'] is a small level at κ, y is in L_d[V'] and in L_d[V], y ∈ V' and y ∉ V.
* `DisagreeAt`: κ itself has two small levels that disagree.
* `DisagreeWithMeasure`: some small level at κ disagrees with V. `DisagreeMixed`: and with each V'' that is a normal measure on κ for a level L_d''[V''], d'' ≥ κ⁺.
* `DisagreeInfinite`: there are infinitely many small levels at κ, each in disagreement with V, any two in disagreement with each other.
* `DisagreeOverList`: no list of κ sets of V that is an element of L[V] decides V: some small level at κ has all these sets as large sets and disagrees with V.
* `DisagreePlusMany`: if each relation on κ is in L[V], there are κ⁺ many small levels as in `DisagreeInfinite`. The condition is an additional assumption.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal

set_option autoImplicit false

universe u

/-- L_d[V'] is a small level at κ, y is in L_d[V'] and in L_d[V], y ∈ V', y ∉ V. (Then the complement κ \ y is also in both levels, it is in V if V is a normal measure on κ, and not in V'.) -/
structure Differ (κ : Ordinal.{u}) (V' : Set ZFSet.{u}) (d : Ordinal.{u}) (y : ZFSet.{u}) (V : Set ZFSet.{u}) : Prop where
  small : SmallAt V' κ d
  mem : y ∈ L V' d
  mem' : y ∈ L V d
  large : y ∈ V'
  not : y ∉ V

/-- **κ itself has two small levels that disagree.** The two levels do not depend on V. -/
def DisagreeAt : Prop := ∀ (κ : Ordinal.{u}), (∃ V : Set ZFSet.{u}, NormalAll V κ) → Disagree κ

/-- **A small level at κ that disagrees with V**, for each normal measure V on κ for all sets and functions. -/
def DisagreeWithMeasure : Prop := ∀ (κ : Ordinal.{u}) (V : Set ZFSet.{u}), NormalAll V κ → ∃ V' d y, Differ κ V' d y V

/-- **The mixed case.** κ has a normal measure for all sets and functions, and V is a normal measure on κ for L_d'[V], where d' ≥ κ⁺. Then some small level at κ disagrees with V. So in
`AgreeFromPlus` it is not enough that one of d, d' is at least κ⁺. -/
def DisagreeMixed : Prop := ∀ (κ d' : Ordinal.{u}) (V V₀ : Set ZFSet.{u}), NormalAll V₀ κ → (Order.succ κ.card).ord ≤ d' → NormalFor V κ d' →
  ∃ V' d y, Differ κ V' d y V ∧ d < d' ∧ y ∈ L V d'

/-- **Infinitely many**: small levels L_{d n}[V' n] at κ, each in disagreement with V; and for m < n the set y m, which is in V' m, is in L_{d n}[V' n], and not in V' n. -/
def DisagreeInfinite : Prop := ∀ (κ : Ordinal.{u}) (V : Set ZFSet.{u}), NormalAll V κ →
  ∃ (V' : ℕ → Set ZFSet.{u}) (d : ℕ → Ordinal.{u}) (y : ℕ → ZFSet.{u}), (∀ n, Differ κ (V' n) (d n) (y n) V) ∧ ∀ m n, m < n → y m ∈ L (V' n) (d n) ∧ y m ∉ V' n

/-- **No list in L[V] decides V.** S ⊆ κ × κ is in some L_e[V], and all rows {ξ < κ : (a, ξ) ∈ S}, a < κ, are in V. Then some small level at κ contains all rows, as large sets, and disagrees with V. -/
def DisagreeOverList : Prop := ∀ (κ e : Ordinal.{u}) (V : Set ZFSet.{u}), NormalAll V κ → ∀ S ∈ L V e, S ⊆ ZFSet.prod κ.toZFSet κ.toZFSet →
  (∀ a < κ, cut κ (fun ξ => ZFSet.pair a.toZFSet ξ.toZFSet ∈ S) ∈ V) →
  ∃ V' d y, Differ κ V' d y V ∧ ∀ a < κ, cut κ (fun ξ => ZFSet.pair a.toZFSet ξ.toZFSet ∈ S) ∈ L V' d ∧ cut κ (fun ξ => ZFSet.pair a.toZFSet ξ.toZFSet ∈ S) ∈ V'

/-- **κ⁺ many**, under the additional assumption that each S ⊆ κ × κ is in some L_e[V]: as `DisagreeInfinite`, with the ordinals i < κ⁺ in place of the numbers n. -/
def DisagreePlusMany : Prop := ∀ (κ : Ordinal.{u}) (V : Set ZFSet.{u}), NormalAll V κ → (∀ S ⊆ ZFSet.prod κ.toZFSet κ.toZFSet, ∃ e, S ∈ L V e) →
  ∃ (V' : Ordinal.{u} → Set ZFSet.{u}) (d : Ordinal.{u} → Ordinal.{u}) (y : Ordinal.{u} → ZFSet.{u}),
    (∀ i < (Order.succ κ.card).ord, Differ κ (V' i) (d i) (y i) V) ∧ ∀ i j, i < j → j < (Order.succ κ.card).ord → y i ∈ L (V' j) (d j) ∧ y i ∉ V' j

end LogicUnity.CrossRepo.PlainMeas
