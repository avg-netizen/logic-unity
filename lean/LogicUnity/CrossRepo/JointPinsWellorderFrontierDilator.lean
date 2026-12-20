import LogicUnity.CrossRepo.JointPinsWellorderSafeType
import LogicUnity.CrossRepo.JointPinsWellorderSampledLimit

/-!
# Closure of the first excluded constant under countable-trace dilators

The numerical cutoff can be read using only the small well-orders
on which the repository's dilators are defined. The converse uses
their countable suborders.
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

def ClosedAt (δ : Ordinal.{u+1}) (P : Predilator) :=
  ∀ (X : Type) [LinearOrder X] [WellFoundedLT X], Ordinal.lift.{u+1} (typeLT X) < δ →
    ∃ _ : WellFoundedLT (P.obj X), Ordinal.lift.{u+1} (typeLT (P.obj X)) < δ

theorem Frontier.closed_iff (t : Frontier z δ) (P : Predilator) :
    ClosedAt δ P ↔ SampledDilator z P := by
  constructor
  · intro h X _ m
    letI := m.wf z
    obtain ⟨w,r⟩ := h X ((t _).mp ((safe_lift z X).mpr m))
    exact (safe_lift z _).mp ((t _).mpr r)
  intro h X _ _ v
  have m := h X ((safe_lift z X).mp ((t _).mpr v))
  letI := m.wf z
  exact ⟨inferInstance,(t _).mp ((safe_lift z _).mpr m)⟩

theorem Frontier.closed (t : Frontier z δ) (P : Dilator)
    [Countable (RnDilatorIteratedCollapse.Trace P.toPredilator)] :
    ClosedAt δ P.toPredilator :=
  (t.closed_iff z _).mpr (fun _ _ h => h.dilator z P)

theorem Frontier.critical_iff (t : Frontier z δ) :
    Critical ↔ ∃ L : AppDyadicCritical.Leveled, ClosedAt δ (@Limit.pred (initial L) (root L)) :=
  (critical_sampled z).trans <| exists_congr fun _ => (t.closed_iff z _).symm

theorem Frontier.tables_iff (t : Frontier z δ) :
    Tables ↔ ∃ L : AppDyadicCritical.Leveled, ClosedAt δ (@Limit.pred (system L) (gen L)) :=
  (tables_sampled z).trans <| exists_congr fun _ => (t.closed_iff z _).symm

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Frontier.closed_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Frontier.closed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Frontier.critical_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Frontier.tables_iff
