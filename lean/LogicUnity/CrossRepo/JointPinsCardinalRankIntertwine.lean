import LogicUnity.CrossRepo.JointPinsCardinalRankPosition

/-!
# Embedding the entire generated slot action into the rank algebra

The ordinal representation reflects order and sends the action
and the critical points of all application words to their actual
counterparts. Consequently all consecutive omission comparisons
hold on the full dyadic slots, including equal-image blocks.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v w

namespace Ground
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open Full.Limit.Stages Full.Limit.Stages.Hierarchy

namespace Rank
open ZFSet Ordinal Order Horizon
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "A" => universeAlgebra ho
local notation "B" => Horizon.algebra (horizon ho)
variable {a b l : (horizon ho).Arrow}
variable {i j k d : Set.Iio o} {x y c r : Space o}
variable {f g h : Space o → Space o}

open Full.Limit
open RealizeDyadicSlots
variable (z : (universeAlgebra ho).A)
local notation " pos₀ " => position z.val z.prop
variable (L : Leveled)
local notation " S₀ " => RealizeClosedShifts.system L

theorem underlying (t : LTerm) :
    (term A z t).val = applied z.val t := by
  induction t with
  | gen => rfl
  | dot t u h k =>
    change Horizon.dot (term A z t).val (term A z u).val =
      Horizon.dot (applied z.val t) (applied z.val u)
    rw [h,k]

theorem slot_word (t : LTerm) (p : ℕ) :
    pos₀ ((S₀).act (term S₀ (gen L) t) p) = (A).act (term A z t) (pos₀ p) := by
  rw [read_term,position_move]
  change _ = Horizon.index (term A z t).val _
  rw [underlying]

theorem slot_crit (t : LTerm) :
    pos₀ ((S₀).crit (term S₀ (gen L) t)) = (A).crit (term A z t) := by
  have c : RealizeClosedShifts.First ((S₀).act (term S₀ (gen L) t)) ((S₀).crit (term S₀ (gen L) t)) :=
    first_cut (term S₀ (gen L) t)
  rw [read_term] at c
  rw [c.unique (first_word L t),position_crit _ _ L]
  change _ = firstMove (term A z t).val
  rw [underlying]

theorem slot_step (i p : ℕ) :
    pos₀ (step (D:=S₀) (gen L) i p) = (A).act (uWord A z i) (pos₀ p) := by
  rw [Full.Limit.step,←u_eval,←u_eval,slot_word]

include z L

theorem all_decreasing (p : ℕ) :
    Antitone (fun i => step (D:=S₀) (gen L) i p) := by
  intro i j e
  rw [← (position_strict z.val z.prop).le_iff_le, slot_step, slot_step]
  exact OrdinalTest.decreasing z _ e

theorem all_squares (i : ℕ) :
    Square (D:=S₀) (gen L) i :=
  fun p => all_decreasing z L p (Nat.le_succ i)

theorem all_ties (i : ℕ) : Ties i :=
  (slot_compare L i).mp (all_squares z L i) |>.2

end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.underlying
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.slot_word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.slot_crit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.slot_step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.all_decreasing
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.all_squares
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.all_ties
