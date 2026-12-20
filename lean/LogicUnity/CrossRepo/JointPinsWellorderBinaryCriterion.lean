import LogicUnity.CrossRepo.JointPinsWellorderBinaryWitness

/-!
# The all-orders assertions as single-root comparisons

The orbit is cofinal and the arrows form a countable term-generated
algebra with no application square root of the generator. Only a bit
per node varies in the family of trees.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}


namespace Bounds
variable {f : ℕ → α → α}


namespace Binary

theorem critical_static :
    Critical ↔ HasModel (fun B J => Exact (actions B J)) := by
  constructor
  · intro h
    obtain ⟨α,l,w,B,J,a,b,c,d,u⟩ := monogenic h
    exact ⟨α,l,w,B,J,a,b,c,d,(exact_iff B J).mpr u⟩
  rintro ⟨α,l,w,B,J,_,_,_,_,u⟩
  exact ((exact_iff B J).mp u).critical

theorem critical_dynamic :
    Critical ↔ HasModel (fun B J => Dynamic B J) := by
  constructor
  · intro h
    obtain ⟨α,l,w,B,J,a,b,c,d,u⟩ := monogenic h
    exact ⟨α,l,w,B,J,a,b,c,d,(dynamic_iff B J d).mpr u⟩
  rintro ⟨α,l,w,B,J,_,_,_,d,u⟩
  exact ((dynamic_iff B J d).mp u).critical

theorem tables_static :
    Tables ↔ HasModel (fun B J => Exact (actions B J)) :=
  critical_tables.symm.trans critical_static

theorem tables_dynamic :
    Tables ↔ HasModel (fun B J => Dynamic B J) :=
  critical_tables.symm.trans critical_dynamic

end Binary

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.critical_static
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.critical_dynamic
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.tables_static
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.tables_dynamic
