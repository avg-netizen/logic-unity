import LogicUnity.CrossRepo.JointPinsWellorderRanges

/-!
# A square-root criterion with no prior totality assumptions

The critical and faithful all-orders tests are equivalent to the
existence of a single arrow J in a well-ordered embedding algebra
such that every countable set of points lies in the range of some
g satisfying g · g = J. All roots are taken in that same algebra.

The cover implies total F by the running-word descent argument.
Conversely the canonical faithful model on the first uncountable
ordinal supplies the cover, together with composition and Laver's laws.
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

def HasCover : Prop :=
  ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
    (B : EmbeddingAlgebra.{0,0} α) (J : B.A), RootCover B J

def HasFaithfulCover : Prop :=
  ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
    (B : EmbeddingAlgebra.{0,0} α) (J : B.A) (C : ComposeLaws B),
    RootCover B J ∧ Function.Injective B.act ∧ Laver B C

theorem faithful_cover_of_tables (h : Tables) : HasFaithfulCover := by
  obtain ⟨L,u⟩ := h
  let D := system L
  let j : D.A := gen L
  let X := FirstUncountable
  haveI : WellFoundedLT (Position (D:=D) j X) :=
    (precise j).mpr (from_countable _ u X)
  have e : Function.Injective D.act := fun _ _ h => Subtype.ext h
  have l : Laver D (compositions L) := RealizeQiUniversality.laws L
  exact ⟨Position j X,inferInstance,inferInstance,algebra X j,factor j ∅,
    composition X j l,RootCover.ofLimit j RootCover.bound,
    algebra_faithful X j e,laver X j l⟩

theorem tables_of_cover (h : HasCover) : Tables := by
  obtain ⟨α,l,w,B,J,c⟩ := h
  exact c.tables

theorem cover_of_faithful (h : HasFaithfulCover) : HasCover := by
  obtain ⟨α,l,w,B,J,C,c,_⟩ := h
  exact ⟨α,l,w,B,J,c⟩

theorem tables_cover : Tables ↔ HasCover :=
  ⟨fun h => cover_of_faithful (faithful_cover_of_tables h),tables_of_cover⟩

theorem critical_cover : Critical ↔ HasCover := critical_tables.trans tables_cover

theorem faithful_cover : HasCover ↔ HasFaithfulCover :=
  ⟨fun h => faithful_cover_of_tables (tables_of_cover h),cover_of_faithful⟩

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.faithful_cover_of_tables
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.tables_cover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.critical_cover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.faithful_cover
