import LogicUnity.CrossRepo.JointPinsWellorderStableNormal

/-!
# Closure under derivative, including the gamma function

Every countable family of stable ordinal functions yields a stable
derivative. Normality of the inputs is needed only for interpreting
that derivative as an enumeration of common fixed points.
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
variable {ι : Type*} {F : ι → Ordinal.{u+1} → Ordinal.{u+1}}

theorem Stable.derivFamily [Countable ι] [Small.{u+1} ι] (h : ∀ i, Stable z (F i)) :
    Stable z (Ordinal.derivFamily F) := by
  apply Stable.normal z (Ordinal.isNormal_derivFamily F)
  · rw [Ordinal.derivFamily_zero]
    exact ((Safe.base z).mono z (show (0:Ordinal.{u+1}) ≤ typeLT O from zero_le)).apply z (Stable.nfpFamily z h)
  intro t _ m
  have e : (t.map succ).map (Ordinal.derivFamily F) =
      ((t.map (Ordinal.derivFamily F)).map succ).map (Ordinal.nfpFamily F) := by
    unfold Term.map
    exact congrArg (Term.mk t.arg) (funext fun a => Ordinal.derivFamily_succ F (t.val a))
  rw [e]
  exact Stable.nfpFamily z h _ (m.succ z)

theorem Stable.deriv (h : Stable z f) : Stable z (Ordinal.deriv f) :=
  Stable.derivFamily z (F:=fun _ : Unit => f) (fun _ => h)

theorem Stable.diagonal_veblen : Stable z (fun a => Ordinal.veblen a 0) := by
  intro t m
  let v : Args o := ⟨t.arg,t.val,fun _ => 0⟩
  have w : Safe z 0 := (Safe.base z).mono z zero_le
  exact Good.veblen z v m ((constant_iff z _ _).mpr w)

theorem Stable.gamma : Stable z Ordinal.gamma :=
  (Stable.diagonal_veblen z).deriv z

theorem Safe.gamma (h : Safe z α) : Safe z (Ordinal.gamma α) :=
  h.apply z (Stable.gamma z)

theorem Safe.gamma_next (h : Safe z α) :
    Safe z (Ordinal.nfp Ordinal.gamma (Order.succ α)) :=
  (h.succ z).apply z ((Stable.gamma z).nfp z)

end Terms

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Stable.derivFamily
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Stable.gamma
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Safe.gamma_next
