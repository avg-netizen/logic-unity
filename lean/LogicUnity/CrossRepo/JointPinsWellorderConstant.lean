import LogicUnity.CrossRepo.JointPinsWellorderGoodTerm

/-!
# Safe bounds are exactly the constant terms in the well-founded part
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


open Bounds
variable {d b : Set.Iio o}

local notation "Lo" => Set.Iio d
local notation "Hi" => Set.Iio ((j) d)
local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop
variable {p q : Set.Iio o} {α β γ : Ordinal.{u+1}}
namespace Terms

variable {x y v : Term o} {P : Term o → Prop}
variable {f : Ordinal.{u+1} → Ordinal.{u+1}}

def constant (p : O) (α : Ordinal.{u+1}) : Term o := ⟨p,fun _ => α⟩

theorem pair_all (p q : O) : Pair z p q (fun _ _ => True) := by
  by_contra k
  obtain ⟨_,_,w⟩ := (pair_not z k).witness z
  exact w trivial

theorem below_iff (x : Term o) (p : O) (α : Ordinal.{u+1}) :
    Below z x α ↔ Lt z x (constant p α) := by
  constructor
  · intro t
    exact ((pair_all z x.arg p).first z t).mono z (fun _ _ k => k.1)
  intro t
  exact (t.pair z).left z (fun _ _ k => k)

theorem constant_iff (p : O) (α : Ordinal.{u+1}) :
    Good z (constant p α) ↔ Safe z α := by
  constructor
  · exact fun t _ u w => t (u.after z ((below_iff z _ p _).mp w))
  intro h w
  obtain ⟨y,l,t⟩ := w.prior z
  exact h y t ((below_iff z _ _ _).mpr l)

theorem Safe.succ (h : Safe z α) : Safe z (Order.succ α) :=
  (constant_iff z (κ 0) _).mp (((constant_iff z _ _).mpr h).succ z)

theorem Safe.natural (n : ℕ) : Safe z n := by
  induction n with
  | zero => exact (Safe.base z).mono z (by simp)
  | succ n ih => simpa only [Nat.cast_succ,Order.succ_eq_add_one] using ih.succ z

theorem Safe.omega : Safe z ω := by
  rw [←Ordinal.iSup_natCast]
  exact countable z _ (natural z)

theorem Good.minimal {P : Term o → Prop} (e : ∃ x, P x)
    (w : ∀ x, P x → Good z (x.map f)) : ∃ x, Least z P f x := by
  obtain ⟨x,u,v⟩ := Good.pick z e w
  exact ⟨x,u,v⟩


end Terms

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.constant_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Safe.succ
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Safe.omega
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Good.minimal
