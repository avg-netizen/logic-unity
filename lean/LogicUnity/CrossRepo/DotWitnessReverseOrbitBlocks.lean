import LogicUnity.CrossRepo.DotWitnessReverseOrbitOptimal

namespace LogicUnity.CrossRepo.DotWitnessReverseOrbitBlocks

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppFiniteSourceSupply
open RoadWitnessRigid (actN_ge)
open AppSingleLevelQiEvaluator (finite_gap)
open DotWitnessReverseOrbitSpine
open DotWitnessReverseMixedSquare (Pair)

def firstMoves (N : ℕ) : LTerm → ℕ
  | .gen => 0
  | .dot g w => firstMoves N w + (if orbit N w 0 < orbit N (.dot g w) 0 then 1 else 0)

theorem firstMoves_le (N : ℕ) (w : LTerm) : firstMoves N w ≤ orbit N w 0 := by
  induction w with
  | gen => simp [firstMoves]
  | dot g w _ IH =>
    have M : orbit N w 0 ≤ orbit N (.dot g w) 0 :=
      (actN_ge (orbit_le N w 0)).trans_eq (orbit_dot N g w 0).symm
    change firstMoves N w + (if orbit N w 0 < orbit N (.dot g w) 0 then 1 else 0) ≤ orbit N (.dot g w) 0
    split <;> omega

theorem holds_first_iff_high {N : ℕ} {g w : LTerm} (B : orbit N (.dot g w) 1 < N) :
    orbit N (.dot g w) 0 = orbit N w 0 ↔ orbit N w 0 < sigN N g := by
  rw [orbit_dot]
  have C0 : orbit N w 0 ≤ orbit N w 1 := actN_ge (orbit_le N w 0)
  have C1 : orbit N w 1 ≤ orbit N (.dot g w) 1 :=
    (actN_ge (orbit_le N w 1)).trans_eq (orbit_dot _ _ _ _).symm
  constructor
  · intro E
    by_contra! L
    have M := moves_active (a:=g) L ((C0.trans C1).trans_lt B)
    omega
  · exact actN_fix

/-- Across an actual pair-state step, the gap between the first two
orbit values cannot decrease. -/
theorem gap_nondecreasing {N : ℕ} {g w : LTerm} (B : orbit N (.dot g w) 1 < N) :
    orbit N w 1 - orbit N w 0 ≤ orbit N (.dot g w) 1 - orbit N (.dot g w) 0 := by
  have C0 : orbit N w 0 ≤ orbit N w 1 := actN_ge (orbit_le N w 0)
  rw [orbit_dot] at B
  have M := finite_gap g C0 B
  rw [orbit_dot,orbit_dot]
  omega

theorem middle_first_moves {N : ℕ} {w : LTerm} (P : Pair N 4 256 w) :
    firstMoves N w ≤ 4 := (firstMoves_le N w).trans_eq P.1

#print axioms firstMoves_le
#print axioms holds_first_iff_high
#print axioms gap_nondecreasing
#print axioms middle_first_moves

end LogicUnity.CrossRepo.DotWitnessReverseOrbitBlocks
