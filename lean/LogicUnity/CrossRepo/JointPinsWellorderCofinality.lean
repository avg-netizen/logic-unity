import LogicUnity.CrossRepo.JointPinsWellorderFinite

/-!
# Countable reflection requires uncountable cofinality

If g · g = J, the point map of g omits the entire interval from
crit g up to (but excluding) crit J. Thus a countable cover produces
square roots with critical points above every countable subset of
the corresponding initial segment.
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

theorem square_moves (h : B.app g g = J) : B.crit g < B.crit J :=
  (B.crit_lt g).trans_eq ((B.crit_app g g).symm.trans (congrArg B.crit h))

theorem square_gap (h : B.app g g = J) {a : α} (l : a < B.crit J)
    (r : a ∈ Set.range (B.act g)) : a < B.crit g := by
  obtain ⟨b,rfl⟩ := r
  rw [← h,B.crit_app,(B.act_strictMono g).lt_iff_lt] at l
  rwa [B.crit_fix _ _ l]

theorem RootCover.above (c : RootCover B J) (S : Set α) (s : S.Countable) :
    ∃ g, B.app g g = J ∧ B.crit g < B.crit J ∧
      ∀ a ∈ S, a < B.crit J → a < B.crit g := by
  obtain ⟨g,r,u⟩ := c S s
  exact ⟨g,r,square_moves r,fun _ v l => square_gap r l (u v)⟩

theorem RootCover.uncountable (c : RootCover B J) : ¬(Set.Iio (B.crit J)).Countable := by
  intro s
  obtain ⟨g,_,t,u⟩ := c.above _ s
  exact lt_irrefl _ (u (B.crit g) t t)

theorem DividesCountably.uncountable (d : DividesCountably B J) :
    ¬(Set.range B.crit).Countable := by
  intro s
  haveI : Countable (Set.range B.crit) := s.to_subtype
  exact d.cover.uncountable (Set.to_countable _)

theorem Reflection.no_countable [Countable α] (B : EmbeddingAlgebra.{v,w} α) (J : B.A) :
    ¬Reflection.Equations B J :=
  fun h => h.divides.uncountable (Set.to_countable _)

theorem small_position (z : D.A) (X : Type) [LinearOrder X] [Countable X] :
    Countable (Position z X) := by
  have h : Function.Surjective (fun p : State X => (levels z X).put p.1 p.2) := by
    intro a
    obtain ⟨F,n,v⟩ := (levels z X).full a
    exact ⟨(F,n),v⟩
  exact h.countable

def HasFiniteReflection : Prop :=
  ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
    (B : EmbeddingAlgebra.{0,0} α) (J : B.A), Reflection.FiniteReflection B J

def HasFiniteEquations : Prop :=
  ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
    (B : EmbeddingAlgebra.{0,0} α) (J : B.A), Reflection.FiniteEquations B J

theorem small_first (h : FirstCritical) :
    ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α) (_ : Countable α)
      (B : EmbeddingAlgebra.{0,0} α) (J : B.A),
      Reflection.FiniteReflection B J ∧ ¬ Reflection.Equations B J := by
  obtain ⟨L,u⟩ := h
  let D := initial L
  let j : D.A := root L
  haveI : Countable (Position j ℕ) := small_position j ℕ
  haveI : WellFoundedLT (Position j ℕ) := (precise j).mpr u
  have e := Reflection.cancel_limit (X:=ℕ) j (Reflection.cancel_initial L)
  exact ⟨Position j ℕ,inferInstance,inferInstance,inferInstance,algebra ℕ j,factor j ∅,
    Reflection.finite_reflects e (DividesFinite.first j),Reflection.no_countable _ _⟩

theorem finite_equations (h : HasFiniteReflection) : HasFiniteEquations := by
  obtain ⟨α,l,w,B,J,q⟩ := h
  exact ⟨α,l,w,B,J,q.equations⟩

theorem of_finite_equations (h : HasFiniteEquations) : FirstCritical := by
  obtain ⟨α,l,w,B,J,e⟩ := h
  exact first_finite.mpr ⟨α,l,w,B,J,e.divides⟩

theorem first_reflection : FirstCritical ↔ HasFiniteReflection := by
  refine ⟨fun h => ?_,fun h => of_finite_equations (finite_equations h)⟩
  obtain ⟨α,l,w,_,B,J,q,_⟩ := small_first h
  exact ⟨α,l,w,B,J,q⟩

theorem first_equations : FirstCritical ↔ HasFiniteEquations :=
  ⟨fun h => finite_equations (first_reflection.mp h),of_finite_equations⟩

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.above
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.uncountable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.DividesCountably.uncountable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.small_first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.first_reflection
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.first_equations
