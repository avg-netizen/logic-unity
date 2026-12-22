import LogicUnity.CrossRepo.JointPinsWellorderIterateSuccessor

/-!
# Countable comparisons from iteration diagrams in the pure membership language
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
variable {B : Model.{u,v} ho} {C : Model.{u,v} ho} {E : Model.{u,t} ho}

variable {X : Type} [LinearOrder X]
variable (ho)

structure Iteration (e : RankEmbedding o) (m : MovesObject e) (X : Type) [LinearOrder X] where
  terminal : Model.{u,v} ho
  stage : X → Model.{u,v} ho
  step : ∀ x, Successor (baseArrow ho e m) (stage x) terminal
  later : ∀ x y, x < y → (step x).Later (step y)

namespace Iteration
open AppDyadicCritical RealizeClosedShifts
open RealizeQiUniversality (initial root)
variable {ho} {e : RankEmbedding o} {m : MovesObject e}
variable (I : Iteration ho e m X)

noncomputable def cone : LevelCone (generator ho e m) I.terminal.finalLeg
    (fun x => (I.stage x).Point) where
  step x := Successor.leg (z:=generator ho e m) (I.step x)
  later x y l := (I.step x).later (I.later x y l)

noncomputable def criticalEmbedding (L : Leveled) :
    Position (D:=initial L) (root L) X ↪o I.terminal.Point :=
  (I.cone.criticalIteration L).embed

noncomputable def tableEmbedding (L : Leveled) :
    Position (D:=system L) (gen L) X ↪o I.terminal.Point :=
  (I.cone.tableIteration L).embed

include I

theorem comparisons (L : Leveled) :
    WellFounded (@Limit.Less X _ (initial L) (root L)) ∧
      WellFounded (@Limit.Less X _ (system L) (gen L)) :=
  I.cone.comparisons L

theorem tests [WellFoundedLT X] [Uncountable X] : Critical ∧ Tables :=
  I.cone.tests

end Iteration

theorem countable_iterations (e : RankEmbedding o) (m : MovesObject e)
    (h : ∀ X : Type, ∀ [LinearOrder X] [WellFoundedLT X] [Countable X],
      Nonempty (Iteration.{u,v} ho e m X)) : Critical ∧ Tables := by
  let L := AppDyadicCritical.leveled_of_F (Strong.total (a:=(generator ho e m).val)
    (generator ho e m).prop)
  refine ⟨⟨L,?_⟩,⟨L,?_⟩⟩
  · exact fun X _ _ _ => ((h X).some.comparisons L).1
  exact fun X _ _ _ => ((h X).some.comparisons L).2

#print axioms Iteration.cone
#print axioms Iteration.criticalEmbedding
#print axioms Iteration.tableEmbedding
#print axioms Iteration.comparisons
#print axioms Iteration.tests
#print axioms countable_iterations

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration
