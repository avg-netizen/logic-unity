import LogicUnity.CrossRepo.JointPinsWellorderDilatorCriterion

/-!
# Exact sampled closure for the critical and table functors

The sampling embedding is arbitrary. No assumption relates it to
the realization of the finite Laver patterns.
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

theorem trace_countable (y : B.A) :
    Countable (RnDilatorIteratedCollapse.Trace (Limit.pred y)) := by
  haveI (n : ℕ) : Countable ((Limit.pred y).obj (Fin n)) := by
    change Countable (Obj y (Fin n))
    haveI : Countable (Room (Fin n)) := by
      change Countable (WithTop (Fin n) × WithTop ℕ)
      infer_instance
    haveI : Countable (RawName y (Fin n)) := by
      unfold RawName State
      infer_instance
    unfold Obj
    infer_instance
  unfold RnDilatorIteratedCollapse.Trace
  infer_instance

theorem sampled_limit_iff (y : B.A) :
    SampledDilator z (Limit.pred y) ↔ CountableTest y := by
  letI := trace_countable y
  rw [sampled_dilator_iff]
  refine ⟨fun h => (countable_iff y).mpr ((own y).forced h),?_⟩
  exact fun h _ _ _ => Limit.preserves h

theorem critical_sampled :
    Critical ↔ ∃ L : AppDyadicCritical.Leveled, SampledDilator z (@Limit.pred (initial L) (root L)) :=
  exists_congr fun _ => (sampled_limit_iff z _).symm

theorem tables_sampled :
    Tables ↔ ∃ L : AppDyadicCritical.Leveled, SampledDilator z (@Limit.pred (system L) (gen L)) :=
  exists_congr fun _ => (sampled_limit_iff z _).symm

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.trace_countable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.sampled_limit_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.critical_sampled
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.tables_sampled
