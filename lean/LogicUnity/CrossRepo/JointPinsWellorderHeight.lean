import LogicUnity.CrossRepo.JointPinsWellorderRank

/-!
# Prescribing the critical point at a regular cardinal
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}

open Cardinal

namespace Size
variable {κ : Cardinal.{0}} {ι : Type}
variable {A : Type} [LinearOrder A] [WellFoundedLT A]
variable {B : EmbeddingAlgebra.{0,0} A} {J : B.A}

open RealizeLaverLists Ordinal

def Prescribed (κ : Cardinal.{0}) : Prop :=
  ∃ (A : Type) (_ : LinearOrder A) (_ : WellFoundedLT A)
    (B : EmbeddingAlgebra.{0,0} A) (J : B.A) (C : ComposeLaws B),
    #A = κ ∧ typein (α:=A) (· < ·) (B.crit J) = κ.ord ∧
    Wide κ B J ∧ Function.Injective B.act ∧ Laver B C ∧
    ∀ x, ∃ n, x < gamma B J n

theorem prescribed (reg : κ.IsRegular) (u : ℵ₀ < κ) :
    Critical ↔ Prescribed κ := by
  constructor
  · intro h
    obtain ⟨L,test⟩ := critical_tables.mp h
    let D := system L
    let j : D.A := gen L
    let X := κ.ord.ToType
    haveI : WellFoundedLT (Position j X) := (precise j).mpr (from_countable _ test X)
    have e : Function.Injective D.act := fun _ _ h => Subtype.ext h
    have l : Laver D (compositions L) := RealizeQiUniversality.laws L
    have c := wide_limit reg j
    refine ⟨Position j X,inferInstance,inferInstance,algebra X j,factor j ∅,
      composition X j l,(upper reg j).antisymm c.lower,?_,c,algebra_faithful X j e,
      laver X j l,factor_cofinal j ∅⟩
    change typein (α:=Position j X) (· < ·) (crit j ((arrows j X).put ∅ j)) = _
    rw [crit_put]
    exact rank j reg u
  rintro ⟨A,l,w,B,J,_,_,_,c,_⟩
  exact (c.cover u).critical

end Size

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Size.prescribed
