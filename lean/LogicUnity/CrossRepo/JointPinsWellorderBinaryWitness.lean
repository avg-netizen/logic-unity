import LogicUnity.CrossRepo.JointPinsWellorderBinaryDynamic
import LogicUnity.CrossRepo.JointPinsWellorderMonogenic
/-!
# Cofinal, monogenic witnesses for the binary criterion

The ambient well-order is the intrinsic iteration at the first
uncountable. Restricting arrows to finite left-distributive terms
keeps the whole critical sequence and all orbital actions.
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

theorem cofinal_model (h : Critical) :
    ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
      (B : EmbeddingAlgebra.{0,0} α) (J : B.A),
      (∀ a, ∃ n, a < kappa B J n) ∧ Solvable (actions B J) := by
  obtain ⟨L,u⟩ := h
  let D := initial L
  let j : D.A := root L
  let X := FirstUncountable
  haveI : WellFoundedLT (Position (D:=D) j X) :=
    (precise j).mpr (from_countable _ u X)
  refine ⟨Position j X,inferInstance,inferInstance,algebra X j,factor j ∅,?_,
    of_cover (RootCover.ofLimit j RootCover.bound)⟩
  intro a
  obtain ⟨n,_,w⟩ := orbit_above L (factor j ∅) (factor_cofinal j ∅) a 0
  exact ⟨n,w.trans_eq (crit_uWord _ _ _)⟩

def HasModel (P : ∀ {α : Type} [LinearOrder α] [WellFoundedLT α]
    (B : EmbeddingAlgebra.{0,0} α), B.A → Prop) :=
  ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
    (B : EmbeddingAlgebra.{0,0} α) (J : B.A),
    Countable B.A ∧ Function.Surjective (term B J) ∧ (∀ g, B.app g g ≠ J) ∧
    (∀ a, ∃ n, a < kappa B J n) ∧ P B J

theorem cofinal_same [WellFoundedLT α] (B : EmbeddingAlgebra.{v,w} α) (J : B.A) (n : ℕ) :
    kappa (generated B J) (main B J) n = kappa B J n := by
  rw [←crit_uWord,←crit_uWord,←u_eval,←u_eval]
  exact congrArg B.crit (same_term B J (uL n))

theorem monogenic (h : Critical) :
    HasModel (fun B J => Solvable (actions B J)) := by
  obtain ⟨α,l,w,B,J,c,u⟩ := cofinal_model h
  refine ⟨α,l,w,generated B J,main B J,countable B J,generated_onto B J,no_root B J,?_,
    (congrArg Solvable (same_actions B J)).mpr u⟩
  intro a
  obtain ⟨n,m⟩ := c a
  exact ⟨n,m.trans_eq (cofinal_same B J n).symm⟩

end Binary

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.cofinal_model
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.cofinal_same
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.monogenic
