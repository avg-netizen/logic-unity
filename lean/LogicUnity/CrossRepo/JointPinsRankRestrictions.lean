import LogicUnity.CrossRepo.JointPinsRankMarked

/-!
# Finite rank bounds for composition and application

To know an application up to d, it suffices to know its right operand
up to d and its left operand at a single graph for that restriction.
Composition uses the image cut of the right operand.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon AppRibbonCopy RealizeLaverLists
open LaverFBridge AppDyadicCritical RealizeQiSource RealizeAbstractTables
open LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RealizeQiTrace
variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
variable {P Q : Pat} {T : Deck} {ms : List ℕ}

open SubtleOmega (Fact)
local notation "γ" => RealizeAbstractTables.gamma A
local notation "Ev" => RealizeQiSource.eval C
local notation "ShapeI" => ReflectionCompletion.ShapedFacts.Shape

local notation "O" => Set.Iio o
local notation "H" => horizon ho
local notation "Ar" => Self ho
variable {d b : Set.Iio o} {u v t w : (universeAlgebra ho).A}

def EqualBelow (d : Set.Iio o) (u v : (universeAlgebra ho).A) :=
  ∀ x, objMem x (levels o d) → u.val.val x = v.val.val x

theorem EqualBelow.lower (h : EqualBelow d u v) (l : b ≤ d) : EqualBelow b u v :=
  fun x p => h x ((H).increasing l p)

theorem EqualBelow.act (h : EqualBelow d u v) {i : O} (l : i < d) :
    (A).act u i = (A).act v i := by
  apply (H).point.injective
  exact (point_index u.val _).trans ((h _ (level_lt.mpr l)).trans (point_index v.val _).symm)

theorem EqualBelow.crit (h : EqualBelow d u v) (l : (A).crit u < d) :
    (A).crit u = (A).crit v := by
  rcases lt_trichotomy ((A).crit u) ((A).crit v) with q|q|q
  · exact ((A).crit_lt u).ne ((h.act l).trans ((A).crit_fix v _ q)).symm |>.elim
  · exact q
  exact ((A).crit_lt v).ne ((h.act (q.trans l)).symm.trans ((A).crit_fix u _ q)).symm |>.elim

theorem EqualBelow.comp (h : EqualBelow d u v) (p : EqualBelow ((A).act u d) t w) :
    EqualBelow d ((C).comp t u) ((C).comp w v) := by
  intro x m
  have b : (H).inside (u.val.val x) ((H).point (Horizon.index u.val d)) := by
    rw [point_index]
    exact (Horizon.Logical.member u.val.prop.1 _ _).mp m
  exact (p _ b).trans (congrArg w.val.val (h x m))

theorem application_bound (d : Set.Iio o) (u : (universeAlgebra ho).A) :
    ∃ b : O, ∀ {v t w : Ar}, EqualBelow d u v → EqualBelow b t w →
      EqualBelow d ((A).app t u) ((A).app w v) := by
  obtain ⟨c,r⟩ := Horizon.code u.val d
  obtain ⟨b,p⟩ := (H).exhaustive c
  refine ⟨b,?_⟩
  intro v t w e f x m
  have r' : (H).Represents d c v.val.val := fun y k => (r y k).trans (e y k)
  have l (q : Ar) : (H).inside x ((H).point (Horizon.index q.val d)) :=
    (H).increasing (Horizon.index_strict q.val).le_apply m
  exact (represented t.val u.val _ _ r x (l t)).symm.trans
    ((congrArg (fun a => (H).eval a x) (f c p)).trans (represented w.val v.val _ _ r' x (l w)))

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.EqualBelow.act
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.EqualBelow.crit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.EqualBelow.comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.application_bound
