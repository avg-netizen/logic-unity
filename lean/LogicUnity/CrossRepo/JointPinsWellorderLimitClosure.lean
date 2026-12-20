import LogicUnity.CrossRepo.JointPinsWellorderOneGrowth

/-!
# Closure at the countable limit of the increasing lower bounds

A single limit ordinal is closed under every predilator whose
output at the first uncountable has smaller order type.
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

theorem testClosed_iSup (w : Monotone δ) (t : ∀ n, TestClosed (δ n)) :
    TestClosed (⨆ n, δ n) := by
  rintro P ⟨e,h⟩ X _ _ l
  obtain ⟨i,u⟩ := Ordinal.lt_iSup_iff.mp h
  obtain ⟨k,m⟩ := Ordinal.lt_iSup_iff.mp l
  let n := max i k
  obtain ⟨v,r⟩ := t n P ⟨e,u.trans_le (w (le_max_left ..))⟩ X
    (m.trans_le (w (le_max_right ..)))
  exact ⟨v,r.trans_le (Ordinal.le_iSup δ n)⟩

theorem Growth.testClosed (t : Growth z δ g) : TestClosed (⨆ n, δ n) :=
  testClosed_iSup t.increasing.monotone (fun n => (t.excluded n).testClosed _)

theorem Growth.below (t : Growth z δ g) (n : ℕ) : δ n < ⨆ i, δ i :=
  (t.increasing (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup δ _)

theorem Growth.large (t : Growth z δ g) :
    Ordinal.nfp gamma (succ (typeLT O)) < ⨆ n, δ n :=
  ((t.excluded 0).large _).trans (t.below z 0)

theorem Growth.sup_later (t : Growth z δ g) {β : Ordinal.{u+1}}
    (u : β < ⨆ n, δ n) : ∃ i, ∀ k ≥ i, β < δ k := by
  obtain ⟨i,h⟩ := Ordinal.lt_iSup_iff.mp u
  exact ⟨i,fun k m => h.trans_le (t.increasing.monotone m)⟩

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.testClosed_iSup
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Growth.testClosed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Growth.large
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Growth.sup_later
