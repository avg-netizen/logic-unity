import LogicUnity.CrossRepo.JointPinsCardinalRankMeasure

/-!
# Finite table order is reverse order of represented ordinals

Every first-column step strictly below the top decreases the
ordinal. A finite number of these steps reaches any prescribed
higher residue. Equality of residues was handled by local tests.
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

theorem score_column (m : Strong a.val) (n : ℕ) (t : LTerm) {k : ℕ}
    (h : k < 2^n - evalL n t) :
    score a (dyadic n) (spin t (k+1)) < score a (dyadic n) (spin t k) := by
  apply Strong.step (a:=a) m (t:=spin t k) (s:=dyadic n) .gen
  apply lt_of_not_ge
  intro w
  exact h.not_ge ((first_cross B a n t).2 w)

theorem score_spin (m : Strong a.val) (n : ℕ) (t : LTerm) {k : ℕ}
    (h : k < 2^n - evalL n t) :
    score a (dyadic n) (spin t (k+1)) < score a (dyadic n) t := by
  induction k with
  | zero => exact score_column m n t h
  | succ k ih => exact (score_column m n t h).trans (ih (by omega))

theorem score_lt (m : Strong a.val) (n : ℕ) {t u : LTerm} (e : evalL n t < evalL n u) :
    score a (dyadic n) u < score a (dyadic n) t := by
  let k := evalL n u - evalL n t - 1
  have b := (evalL_range n u).2
  have h : k < 2^n - evalL n t := by unfold k; omega
  have p : evalL n (spin t (k+1)) = evalL n u := by
    rw [spin_read n t _ h]
    unfold k
    omega
  exact (score_eq m n p).symm.trans_lt (score_spin m n t h)

theorem score_order (m : Strong a.val) (n : ℕ) (t u : LTerm) :
    score a (dyadic n) u ≤ score a (dyadic n) t ↔ evalL n t ≤ evalL n u := by
  constructor
  · exact fun h => le_of_not_gt fun e => h.not_gt (score_lt m n e)
  intro h
  rcases h.eq_or_lt with h|h
  · exact (score_eq m n h).symm.le
  exact (score_lt m n h).le

theorem near_iff (m : Strong a.val) (n : ℕ) (t u : LTerm) :
    Local (gamma B a n) (applied a t).val (applied a u).val ↔ evalL n t = evalL n u := by
  refine ⟨fun e => ?_,near_equal m n⟩
  have q : score a (dyadic n) t = score a (dyadic n) u :=
    measure_eq (Strong.prelimit (a:=applied a (dyadic n)) (m.term _))
      (m.term t) (m.term u) e
  exact le_antisymm ((score_order m n t u).mp q.ge) ((score_order m n u t).mp q.le)

end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.score_column
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.score_spin
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.score_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.score_order
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.near_iff
