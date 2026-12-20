import LogicUnity.CrossRepo.JointPinsCardinalRankValues

/-!
# Every dyadic slot is a concrete ordinal of the rank algebra

A single strictly increasing map sends the block starts to the
critical values. It intertwines every word, including the
generator, on every slot.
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

open RealizeDyadicSlots
variable (a : Horizon.Arrow (horizon ho)) (af : Strong a.val)

noncomputable def position (p : ℕ) := address a af (level p) (label p)

theorem position_mark (n : ℕ) (t : LTerm) :
    position a af (mark n t) = address a af n t := by
  rw [position,level_mark]
  exact le_antisymm ((address_order a af n _ _).mpr (decode n t).ge)
    ((address_order a af n _ _).mpr (decode n t).le)

theorem position_start (n : ℕ) : position a af (start n) = gamma B a n := by
  rw [← mark_top,position_mark,address_top]

theorem position_strict : StrictMono (position a af) := by
  intro p q h
  rw [← encode p,← encode q] at h ⊢
  rw [position_mark,position_mark]
  rcases mark_lt.mp h with l|⟨e,l⟩
  · exact (address_bounds a af _ _).2.trans_le
      (((RealizeAbstractTables.strict B a).monotone l).trans (address_bounds a af _ _).1)
  rw [e] at l ⊢
  exact lt_of_not_ge fun m => l.not_ge ((address_order a af _ _ _).mp m)

theorem position_move (L : Leveled) (u : LTerm) (p : ℕ) :
    position a af (RealizeDyadicSlots.move L u p) =
      Horizon.index (applied a u) (position a af p) := by
  rw [RealizeDyadicSlots.move,position_mark,position]
  apply before_strict.injective
  rw [← read_address]
  exact score_move af L _ _ _ (read_address a af _ _)

theorem position_crit (L : Leveled) (t : LTerm) :
    position a af (start (sig L t)) = firstMove (applied a t) := by
  rw [position_start]
  exact (RealizeAbstractTables.identifies B a L t).symm

theorem position_order (L : Leveled) (u v : LTerm) (p : ℕ) :
    RealizeDyadicSlots.move L u p ≤ RealizeDyadicSlots.move L v p ↔
      Horizon.index (applied a u) (position a af p) ≤
      Horizon.index (applied a v) (position a af p) := by
  rw [← position_move a af L,← position_move a af L,(position_strict a af).le_iff_le]

end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.position_mark
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.position_start
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.position_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.position_move
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.position_crit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.position_order
