import LogicUnity.CrossRepo.DotWitnessReverseMixedSquareFail
import LogicUnity.CrossRepo.RoadStem256

namespace LogicUnity.CrossRepo.DotWitnessReverseShiftWindow

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction
open Proofs.III25
open RealizeTapePointwise
open RoadWitnessRigid (same_residue)
open AppMovingObserver (evalL_residue)
open DotWitnessReverseMixedSquare (Pair)

variable {a k : ℕ}

private theorem slide (R : Returns a 0) (K : k ≤ a) (i : ℕ) :
    actN (a+k) (jumpWord a) i = a + min k i := by
  obtain ⟨_,A,B⟩ := R.actions
  have E (j : ℕ) (J : j ≤ k) : actN (a+k) (jumpWord a) j = a+j := by
    have V := shift_interval A B (Nat.lt_succ_self (2*a)) (J.trans K)
    rw [actN_project (show a+k≤2*a+1 by omega),V,min_eq_right (by omega)]
  rcases le_or_gt i k with L|L
  · rw [E _ L,min_eq_right L]
  · have V := (actN_mono (a+k) (jumpWord a) L.le)
    rw [E _ le_rfl] at V
    rw [min_eq_left L.le]
    exact (sigN_le _ _).antisymm V

/-- Every observation in the cap-k window shifts by a. -/
theorem action (R : Returns a 0) (K : k ≤ a) (w : LTerm) (i : ℕ) (I : i ≤ k) :
    actN (a+k) (.dot (jumpWord a) w) (a+i) = a + actN k w i := by
  have E := actN_app (a+k) (jumpWord a) w i
  rwa [slide R K i,min_eq_right I,slide R K,←actN_project (show k≤a+k by omega)] at E

theorem signature (R : Returns a 0) (K : k ≤ a) (w : LTerm) :
    sigN (a+k) (.dot (jumpWord a) w) = a+sigN k w := by
  rw [sigN_app,slide R K,←sigN_project (show k≤a+k by omega)]

/-- The shift covers *all* numerals with critical index at least a at the
shifted cutoff, not just an arbitrarily chosen subfamily of words. -/
theorem onto (R : Returns a 0) (K : k ≤ a) {z : LTerm} (Z : a ≤ sigN (a+k) z) :
    ∃ w, evalL (a+k) (.dot (jumpWord a) w) = evalL (a+k) z := by
  obtain ⟨d,D⟩ := (sigN_at_table z (show a≤a+k by omega)).mp Z
  have DP : 0 < d := by
    have P := (evalL_range (a+k) z).1
    rw [D] at P
    exact Nat.pos_of_mul_pos_left P
  have DB : d ≤ 2^k := by
    have B := (evalL_range (a+k) z).2
    rw [D,pow_add] at B
    exact Nat.le_of_mul_le_mul_left B (Nat.two_pow_pos _)
  let w := shiftWord (d-1)
  have DT : d ≤ 2^a := DB.trans (Nat.pow_le_pow_right (by decide) K)
  have Big : d ≤ 2^(2*a+1) := DT.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have AB : evalL (2*a+1) (jumpWord a) = 2^a-1 :=
    numeral_at (by have := R.lt; exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)))
      (by have : (2:ℕ)^a ≤ 2^(2*a+1) := Nat.pow_le_pow_right (by decide) (by omega); omega)
  have E : evalL (2*a+1) (.dot (jumpWord a) w) = 2^a*d := by
    change value (2^(2*a+1)) (evalL (2*a+1) (jumpWord a)) (evalL (2*a+1) w) = _
    rw [AB,show evalL (2*a+1) w = d from numeral_at DP Big]
    exact R.linear DP DT
  refine ⟨w,(evalL_residue (show a+k≤2*a+1 by omega) _).symm.trans ?_⟩
  rw [E,←D]
  exact positiveResidue_identity (evalL_range _ _).1 (evalL_range _ _).2

/-- The local failure survives in every returned window of width 17:
the high pair is a → a+1 and the two observation inputs are a+1 and a+4. -/
theorem shifted_observation_failure (R : Returns a 0) (K : 17 ≤ a) :
    ∃ x y, Pair (a+17) a (a+1) x ∧ Pair (a+17) a (a+1) y ∧
      ¬ ∃ z, Pair (a+17) a (a+1) z ∧
        actN (a+17) (.dot z z) (a+1) = actN (a+17) (.dot x y) (a+1) ∧
        actN (a+17) (.dot z z) (a+4) = actN (a+17) (.dot x y) (a+4) := by
  obtain ⟨x,y,X,Y,Bad⟩ := DotWitnessReverseMixedSquareFail.observation_failure
  let g := jumpWord a
  have Lift (w : LTerm) (P : Pair 17 0 1 w) : Pair (a+17) a (a+1) (.dot g w) := by
    have S := signature R K w
    have A := action R K w 0 (by decide)
    change sigN 17 w = 0 ∧ actN 17 w 0 = 1 at P
    rw [P.1,Nat.add_zero] at S
    rw [P.2,Nat.add_zero] at A
    exact ⟨S,A⟩
  refine ⟨.dot g x,.dot g y,Lift x X,Lift y Y,?_⟩
  rintro ⟨z,Z,C,D⟩
  obtain ⟨w,W⟩ := onto R K Z.1.ge
  have S := (same_residue W).1
  have A := (same_residue W).2 a
  have SP := signature R K w
  have AP := action R K w 0 (by decide)
  simp only [Nat.add_zero] at AP
  rw [Z.1,SP] at S
  rw [Z.2,AP] at A
  have WP : Pair 17 0 1 w := ⟨by omega,by omega⟩
  have V : evalL (a+17) (.dot z z) = evalL (a+17) (.dot g (.dot w w)) := by
    rw [dyadicLD]
    change value (2^(a+17)) (evalL (a+17) z) (evalL (a+17) z) =
      value (2^(a+17)) (evalL (a+17) (.dot g w)) (evalL (a+17) (.dot g w))
    rw [W]
  have T := same_residue V
  have U := same_residue (dyadicLD (a+17) g x y)
  apply Bad
  refine ⟨w,WP,?_⟩
  have K1 := C
  have K4 := D
  rw [T.2,← U.2 (a+1),action R K _ 1 (by decide),action R K _ 1 (by decide)] at K1
  rw [T.2,← U.2 (a+4),action R K _ 4 (by decide),action R K _ 4 (by decide)] at K4
  exact ⟨by omega,by omega⟩

#print axioms onto
#print axioms shifted_observation_failure

end LogicUnity.CrossRepo.DotWitnessReverseShiftWindow

