import LogicUnity.CrossRepo.JointPinsWellorderOneSample
import LogicUnity.CrossRepo.JointPinsWellorderFrontierDilator

/-!
# An ordinal closure law at every failed comparison

This formulation has no sampling terms. For every predilator,
closure of the initial segment is decided by the output at the
first uncountable ordinal. There is no restriction on trace size.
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


open RnDilatorIteratedCollapse (Predilator Dilator)
open RealizeQiUniversality (initial root)
open RealizeAbstractTables RealizeClosedShifts
universe w
variable {B : EmbeddingAlgebra.{0,w} ℕ} {y : B.A}
variable {δ : Ordinal.{u+1}}

def Under (δ : Ordinal.{u+1}) (X : Type) [LinearOrder X] :=
  ∃ _ : WellFoundedLT X, Ordinal.lift.{u+1} (typeLT X) < δ

def TestClosed (δ : Ordinal.{u+1}) :=
  ∀ P : Predilator, Under δ (P.obj FirstUncountable) → ClosedAt δ P

theorem Frontier.under (t : Frontier z δ) (X : Type) [LinearOrder X] :
    Under δ X ↔ Preserves z X := by
  constructor
  · rintro ⟨_,l⟩
    exact (safe_lift z _).mp ((t _).mpr l)
  intro h
  letI := h.wf z
  exact ⟨inferInstance,(t _).mp ((safe_lift z _).mpr h)⟩

theorem Frontier.one (t : Frontier z δ) (P : Predilator) :
    ClosedAt δ P ↔ Under δ (P.obj FirstUncountable) :=
  (t.closed_iff z _).trans ((one_sample z P).trans (t.under z _).symm)

theorem Frontier.testClosed (t : Frontier z δ) : TestClosed δ :=
  fun _ => (t.one z _).mpr

theorem Failure.dilator_limit {R : Bounds.Problem} {i : ℕ} {a : O}
    (t : Failure z R i a) :
    ∃ δ ≤ R.rank (Bounds.actions A z) i a, Ordinal.nfp gamma (succ (typeLT O)) < δ ∧
      TestClosed δ := by
  obtain ⟨δ,m,u⟩ := t.frontier z
  exact ⟨δ,m,u.large z,u.testClosed z⟩

theorem critical_one_sample :
    Critical ↔ ∃ L : AppDyadicCritical.Leveled,
      Preserves z (@Obj (initial L) (root L) FirstUncountable _) :=
  (critical_sampled z).trans <| exists_congr fun _ => one_sample z _

theorem tables_one_sample :
    Tables ↔ ∃ L : AppDyadicCritical.Leveled,
      Preserves z (@Obj (system L) (gen L) FirstUncountable _) :=
  (tables_sampled z).trans <| exists_congr fun _ => one_sample z _

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Frontier.one
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Frontier.testClosed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Failure.dilator_limit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.critical_one_sample
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.tables_one_sample
