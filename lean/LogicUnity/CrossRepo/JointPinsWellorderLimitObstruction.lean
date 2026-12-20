import LogicUnity.CrossRepo.JointPinsWellorderLimitClosure

/-!
# A single countable-cofinality obstruction for one problem

Every smaller proposed rank bound eventually fails in all columns.
The ordinal against which it is compared has the size of the rank
and satisfies the one-input predilator closure law.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Cardinal Terms
variable {δ : ℕ → Ordinal.{u+1}}
local notation "act" => Bounds.actions A z
local notation "F" => fun n => Bounds.actions A (D n)
variable {g : ℕ → ℕ}

theorem Growth.card (t : Growth z δ g) : (⨆ n, δ n).card = #O := by
  letI : Infinite O := Infinite.of_injective (κ) (kappa_strictMono A z).injective
  have m (n) : (δ n).card = #O := (t.excluded n).card _
  apply le_antisymm
  · exact Ordinal.card_iSup_le_lift (by
      rw [mk_nat,Cardinal.lift_aleph0,Cardinal.lift_id']
      exact aleph0_le_mk_iff.mpr inferInstance)
      (fun i => (m i).le)
  exact (m 0).symm.trans_le (Ordinal.card_le_card (Ordinal.le_iSup δ 0))

theorem Growth.cof (t : Growth z δ g) : (⨆ n, δ n).cof = ℵ₀ := by
  simpa only [Order.cof_nat,Cardinal.lift_id',Cardinal.lift_aleph0] using
    Ordinal.lift_cof_iSup t.increasing

structure LimitBound (o : Ordinal.{u}) (μ : Ordinal.{u+1}) : Prop where
  high : Ordinal.nfp gamma (succ (typeLT (Set.Iio o))) < μ
  closed : TestClosed μ
  size : μ.card = #(Set.Iio o)
  cof : μ.cof = ℵ₀
  prior : ∀ β < μ, ∃ α < μ, β < α ∧ TestClosed α

theorem Growth.bound (t : Growth z δ g) : LimitBound o (⨆ n, δ n) := by
  refine ⟨t.large z,t.testClosed z,t.card z,t.cof z,?_⟩
  intro β h
  obtain ⟨i,m⟩ := Ordinal.lt_iSup_iff.mp h
  exact ⟨_,t.below z i,m,(t.excluded i).testClosed _⟩

theorem one_limit (h : ¬ Critical) :
    ∃ R : Bounds.Problem, ∃ t : R.Feasible act,
    ∃ μ, LimitBound o μ ∧ ∀ β < μ, ∃ n, ∀ k ≥ n, ∀ d,
      ∃ a b, Blocking (D k) R (column z t k) (column z t (k+1)) d a b ∧
        β < R.rank ((F) k) b (column z t k a) := by
  obtain ⟨R,t,δ,g,e,b⟩ := one_growth z h
  refine ⟨R,t,_,e.bound z,?_⟩
  intro β l
  obtain ⟨i,m⟩ := Ordinal.lt_iSup_iff.mp l
  refine ⟨g i,?_⟩
  intro k v d
  obtain ⟨a,c,u,r⟩ := b i k v d
  exact ⟨a,c,u,m.trans_le r⟩

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Growth.card
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Growth.cof
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Growth.bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.one_limit
