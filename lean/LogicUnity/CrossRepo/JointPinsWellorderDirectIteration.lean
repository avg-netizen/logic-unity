import LogicUnity.CrossRepo.JointPinsWellorderDirectGraphs

/-!
# A well-founded membership iteration from just the comparison of levels
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)

open AppDyadicCritical RealizeClosedShifts
open RealizeQiUniversality (initial root)
variable {z} (h : Sound z X)

theorem Sound.prefix (a : X) (h : Sound z X) : Sound z (Set.Iio a) :=
  pull_sound z (inclusion a) h

noncomputable def Sound.step (h : Sound z X) (a : X) :
    Successor z.val (h.prefix a).model h.model where
  pre := pre z a
  post := post z a
  triangle := push_empty z (inclusion a)
  across := across z a

noncomputable def Sound.iteration (h : Sound z X) :
    Iteration ho (asEmbedding ho z) (asEmbedding_moves ho z) X where
  terminal := h.model
  stage a := (h.prefix a).model
  step := h.step
  later _ _ l := later z l

include h

theorem Sound.comparisons (L : Leveled) :
    WellFounded (@Limit.Less X _ (initial L) (root L)) ∧
      WellFounded (@Limit.Less X _ (RealizeClosedShifts.system L) (gen L)) :=
  h.iteration.comparisons L

theorem Sound.tests [WellFoundedLT X] [Uncountable X] : Critical ∧ Tables :=
  h.iteration.tests

omit h in
theorem of_countable_levels (z : (universeAlgebra ho).A)
    (t : ∀ X : Type, ∀ [LinearOrder X] [WellFoundedLT X] [Countable X],
      WellFounded (Less z (X:=X))) : Critical ∧ Tables :=
  countable_iterations ho (asEmbedding ho z) (asEmbedding_moves ho z)
    (fun X _ _ _ => ⟨((exact_test z X).mpr (t X)).iteration⟩)

#print axioms Sound.prefix
#print axioms Sound.step
#print axioms Sound.iteration
#print axioms Sound.comparisons
#print axioms Sound.tests
#print axioms of_countable_levels

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
