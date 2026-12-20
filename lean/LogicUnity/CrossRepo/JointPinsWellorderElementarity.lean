import LogicUnity.CrossRepo.JointPinsWellorderEquations

/-!
# Exact strength of the countable reflection fragment

It suffices to reflect solvability of countable systems of positive
equations along one left translation. A model with faithful action,
Laver composition, and the extension property already follows.
This is existential reflection with countable parameters and witnesses.
No claim of unrestricted elementarity is involved.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}

variable [WellFoundedLT α] {B : EmbeddingAlgebra.{v,w} α}
variable {J g : B.A}

open RealizeLaverLists

def HasEquations : Prop :=
  ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
    (B : EmbeddingAlgebra.{0,0} α) (J : B.A), Reflection.Equations B J

def HasReflection : Prop :=
  ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
    (B : EmbeddingAlgebra.{0,0} α) (J : B.A) (C : ComposeLaws B),
    Function.Injective B.act ∧ Laver B C ∧ Reflection.Extends B J ∧ Reflection.Reflects B J

theorem reflection_of_tables (h : Tables) : HasReflection := by
  obtain ⟨L,u⟩ := h
  let D := system L
  let j : D.A := gen L
  let X := FirstUncountable
  haveI : WellFoundedLT (Position (D:=D) j X) :=
    (precise j).mpr (from_countable _ u X)
  have e : Function.Injective D.act := fun _ _ h => Subtype.ext h
  have l : Laver D (compositions L) := RealizeQiUniversality.laws L
  have f := algebra_faithful X j e
  have v := Reflection.extends_of_divides f (DividesCountably.ofLimit j RootCover.bound)
  exact ⟨Position j X,inferInstance,inferInstance,algebra X j,factor j ∅,
    composition X j l,f,laver X j l,v,v.reflects⟩

theorem equations_of_reflection (h : HasReflection) : HasEquations := by
  obtain ⟨α,l,w,B,J,C,_,_,_,r⟩ := h
  exact ⟨α,l,w,B,J,r.equations⟩

theorem critical_of_equations (h : HasEquations) : Critical := by
  obtain ⟨α,l,w,B,J,e⟩ := h
  exact e.critical

theorem critical_reflection : Critical ↔ HasReflection :=
  ⟨fun h => reflection_of_tables (critical_tables.mp h),
    fun h => critical_of_equations (equations_of_reflection h)⟩

theorem critical_equations : Critical ↔ HasEquations :=
  ⟨fun h => equations_of_reflection (critical_reflection.mp h),critical_of_equations⟩

theorem tables_equations : Tables ↔ HasEquations := critical_tables.symm.trans critical_equations

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.reflection_of_tables
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.critical_reflection
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.critical_equations
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.tables_equations
