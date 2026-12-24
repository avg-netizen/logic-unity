import LogicUnity.CrossRepo.RoadCrossRootMainPlainMix

/-!
# One measure: how many small levels at κ disagree

Definitions and statements only, no proofs. The file uses `RoadCrossRootMainPlainMix` (definitions, `Differ`) and nothing else of the project. The statements are proved in
`RoadCrossRootMainCoitMnyPlainProof`.

V is a normal measure on κ for all sets and functions (`NormalAll V κ`), L[V] the union of all levels L_e[V].

* `OntoIn V κ i`: some function in L[V] maps κ onto i. `IsPlus V κ ν`: ν is the least ordinal above κ without such a function, "κ⁺ of L[V]". `PlusExists`: there is exactly one, and it is at most κ⁺.
* `Family κ V ν V' d y`: small levels L_{d i}[V' i] at κ for i < ν, each in disagreement with V, any two in disagreement with each other.
* `DisagreePlusL`: **there is such a family for ν = κ⁺ of L[V].** `DisagreeKappa`: so there is one for ν = κ, and κ is uncountable.
* `DisagreeFull`: there is one for ν = κ⁺, if κ⁺ of L[V] is κ⁺. This is an additional assumption. `RelationsEnough`: it holds if each relation on κ is in L[V], the assumption of `DisagreePlusMany`.
* `FamilyBound`: in each such family, the sets y i are different subsets of κ in L[V]. So a family cannot have more members than L[V] has subsets of κ.
* `FamilyCard`: **the number in `DisagreePlusL` is exact for such families**: if ν is longer than κ⁺ of L[V], it still has at most as many elements.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal

set_option autoImplicit false

universe u

/-- **Some function in L[V] maps κ onto i.** The function is a set h of pairs (a, j), a < κ, j < i. -/
def OntoIn (V : Set ZFSet.{u}) (κ i : Ordinal.{u}) : Prop := ∃ e, ∃ h ∈ L V e, (∀ w ∈ h, ∃ a < κ, ∃ j < i, w = ZFSet.pair a.toZFSet j.toZFSet) ∧
  (∀ a < κ, ∃! j, j < i ∧ ZFSet.pair a.toZFSet j.toZFSet ∈ h) ∧ ∀ j < i, ∃ a < κ, ZFSet.pair a.toZFSet j.toZFSet ∈ h

/-- **ν is κ⁺ of L[V]**: the least ordinal above κ onto which no function in L[V] maps κ. -/
structure IsPlus (V : Set ZFSet.{u}) (κ ν : Ordinal.{u}) : Prop where
  above : κ < ν
  not : ¬ OntoIn V κ ν
  least : ∀ i, κ < i → i < ν → OntoIn V κ i

/-- Small levels L_{d i}[V' i] at κ, i < ν, each in disagreement with V on y i; and for i < j the set y i, which is in V' i, is in L_{d j}[V' j], and not in V' j. -/
def Family (κ : Ordinal.{u}) (V : Set ZFSet.{u}) (ν : Ordinal.{u}) (V' : Ordinal.{u} → Set ZFSet.{u}) (d : Ordinal.{u} → Ordinal.{u}) (y : Ordinal.{u} → ZFSet.{u}) : Prop :=
  (∀ i < ν, Differ κ (V' i) (d i) (y i) V) ∧ ∀ i j, i < j → j < ν → y i ∈ L (V' j) (d j) ∧ y i ∉ V' j

/-- κ⁺ of L[V] exists, is unique, and is at most κ⁺. V is any set here. -/
def PlusExists : Prop := ∀ (κ : Ordinal.{u}) (V : Set ZFSet.{u}), (∃! ν, IsPlus V κ ν) ∧ ∀ ν, IsPlus V κ ν → ν ≤ (Order.succ κ.card).ord

/-- **As many as κ⁺ of L[V] has elements**, for each normal measure V on κ for all sets and functions. -/
def DisagreePlusL : Prop := ∀ (κ : Ordinal.{u}) (V : Set ZFSet.{u}), NormalAll V κ → ∀ ν, IsPlus V κ ν → ∃ V' d y, Family κ V ν V' d y

/-- **κ many**, and κ is uncountable. -/
def DisagreeKappa : Prop := ∀ (κ : Ordinal.{u}) (V : Set ZFSet.{u}), NormalAll V κ → ℵ₀ < κ.card ∧ ∃ V' d y, Family κ V κ V' d y

/-- **κ⁺ many**, under the additional assumption that κ⁺ of L[V] is κ⁺. -/
def DisagreeFull : Prop := ∀ (κ : Ordinal.{u}) (V : Set ZFSet.{u}), NormalAll V κ → IsPlus V κ (Order.succ κ.card).ord → ∃ V' d y, Family κ V (Order.succ κ.card).ord V' d y

/-- The assumption of `DisagreePlusMany` implies the one of `DisagreeFull`. -/
def RelationsEnough : Prop := ∀ (κ : Ordinal.{u}) (V : Set ZFSet.{u}), NormalAll V κ → (∀ S ⊆ ZFSet.prod κ.toZFSet κ.toZFSet, ∃ e, S ∈ L V e) → IsPlus V κ (Order.succ κ.card).ord

/-- **The bound**: the y i of a family are different subsets of κ in L[V]. -/
def FamilyBound : Prop := ∀ (κ ν : Ordinal.{u}) (V : Set ZFSet.{u}) (V' : Ordinal.{u} → Set ZFSet.{u}) (d : Ordinal.{u} → Ordinal.{u}) (y : Ordinal.{u} → ZFSet.{u}), Family κ V ν V' d y →
  (∀ i < ν, y i ⊆ κ.toZFSet ∧ ∃ e, y i ∈ L V e) ∧ ∀ i j, i < j → j < ν → y i ≠ y j

/-- **The bound as a number**: a family has at most as many members as κ⁺ of L[V] has elements. -/
def FamilyCard : Prop := ∀ (κ ν μ : Ordinal.{u}) (V : Set ZFSet.{u}) (V' : Ordinal.{u} → Set ZFSet.{u}) (d : Ordinal.{u} → Ordinal.{u}) (y : Ordinal.{u} → ZFSet.{u}), NormalAll V κ → IsPlus V κ μ → Family κ V ν V' d y →
  ν.card ≤ μ.card

end LogicUnity.CrossRepo.PlainMeas
