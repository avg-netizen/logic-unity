import LogicUnity.CrossRepo.DotWitnessReverseOrbitShell
import LogicUnity.CrossRepo.RoadStem256Base

namespace LogicUnity.CrossRepo.DotWitnessReverseShellCollapse

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction AppFiniteSourceSupply
open Proofs.III25
open RealizeTapePointwise (numeral_at)
open RoadWitnessRigid (same_residue actN_ge)
open DotWitnessReverseOrbitShell (wrap wrap_sig Core middle_core)
open DotWitnessReverseOrbitSpine (rightDepth orbit orbit_dot)
open DotWitnessReverseMixedSquare (Pair)

private theorem wrap_distrib (N : ℕ) (xs : List LTerm) (u v : LTerm) :
    evalL N (wrap xs (.dot u v)) = evalL N (.dot (wrap xs u) (wrap xs v)) := by
  induction xs with
  | nil => rfl
  | cons g xs IH =>
    change evalL N (.dot g (wrap xs (.dot u v))) =
      evalL N (.dot (.dot g (wrap xs u)) (.dot g (wrap xs v)))
    rw [←dyadicLD]
    change value (2^N) (evalL N g) (evalL N (wrap xs (.dot u v))) =
      value (2^N) (evalL N g) (evalL N (.dot (wrap xs u) (wrap xs v)))
    rw [IH]

private theorem cyclic_pred {N : ℕ} (b : ℕ) (P : 0<b) (B : b≤2^N) :
    ∃ z : LTerm, evalL N (.dot z .gen) = b := by
  rcases eq_or_ne b 1 with rfl|H
  · refine ⟨shiftWord (2^N-1),?_⟩
    change value (2^N) (evalL N (shiftWord (2^N-1))) 1 = 1
    rw [show evalL N (shiftWord (2^N-1))=2^N from numeral_at (Nat.two_pow_pos _) le_rfl]
    exact (value_source _).top Nat.one_pos Nat.one_le_two_pow
  · have Q : 0<b-1 := by omega
    have C : b-1<2^N := by omega
    refine ⟨shiftWord (b-1-1),?_⟩
    change value (2^N) (evalL N (shiftWord (b-1-1))) 1 = b
    rw [show evalL N (shiftWord (b-1-1))=b-1 from numeral_at Q C.le,
      (value_source _).first Q C]
    omega

/-- Every composition of left applications at one finite cap has the
same action on all terms as one left application. This is a cap-local
statement: it does not produce one pure term working at all caps. -/
theorem collapse (N : ℕ) (xs : List LTerm) :
    ∃ g : LTerm, ∀ w, evalL N (.dot g w) = evalL N (wrap xs w) := by
  obtain ⟨P,B⟩ := evalL_range N (wrap xs .gen)
  obtain ⟨g,G⟩ := cyclic_pred _ P B
  refine ⟨g,?_⟩
  intro w
  induction w with
  | gen => exact G
  | dot u v UH VH =>
    rw [dyadicLD,wrap_distrib]
    change value (2^N) (evalL N (.dot g u)) (evalL N (.dot g v)) =
      value (2^N) (evalL N (wrap xs u)) (evalL N (wrap xs v))
    rw [UH,VH]

/-- The four-factor core's high-critical shell is exactly one high
row at the chosen cap, on all observations. -/
theorem middle_one_row {N : ℕ} {w : LTerm} (N4 : 4<N) (W : Pair N 4 256 w) :
    ∃ c g, Core N c ∧ sigN N c = 4 ∧ rightDepth c≤4 ∧ 4<sigN N g ∧
      evalL N (.dot g c) = evalL N w := by
  obtain ⟨c,xs,C,A,D,X,E⟩ := middle_core N4 W
  obtain ⟨g,G⟩ := collapse N xs
  have S := (same_residue (G c)).1
  rw [sigN_app,A,wrap_sig A X] at S
  have H : 4<sigN N g := by
    by_contra! F
    have B := moves_active (a:=g) F N4
    omega
  exact ⟨c,g,C,A,D,H,(G c).trans E⟩

/-- If the core already hits 256, it is no worse on the whole orbit.
Otherwise the one remaining row moves the core's second point to 256
and its critical index lies above 4 and at most that second point. -/
theorem middle_one_row_cases {N : ℕ} {w : LTerm} (N4 : 4<N) (W : Pair N 4 256 w) :
    ∃ c g, Core N c ∧ sigN N c = 4 ∧ rightDepth c≤4 ∧ 4<sigN N g ∧
      (∀ i, orbit N w i = actN N g (orbit N c i)) ∧
      ((orbit N c 1 = 256 ∧ ∀ i, orbit N c i ≤ orbit N w i) ∨
        (orbit N c 1 < 256 ∧ sigN N g≤orbit N c 1)) := by
  obtain ⟨c,g,C,A,D,H,E⟩ := middle_one_row N4 W
  have Q (i : ℕ) : orbit N (.dot g c) i = orbit N w i := by
    induction i with
    | zero => exact (same_residue E).1
    | succ i IH =>
      rw [DotWitnessReverseOrbitSpine.orbit_succ,DotWitnessReverseOrbitSpine.orbit_succ,IH]
      exact (same_residue E).2 _
  have T (i : ℕ) : orbit N w i = actN N g (orbit N c i) := (Q i).symm.trans (orbit_dot N g c i)
  have L (i : ℕ) : orbit N c i ≤ orbit N w i :=
    (actN_ge (DotWitnessReverseOrbitSpine.orbit_le N c i)).trans_eq (T i).symm
  have R : orbit N w 1 = 256 := by
    change actN N w (sigN N w) = 256
    rw [W.1,W.2]
  refine ⟨c,g,C,A,D,H,T,?_⟩
  rcases (L 1).eq_or_lt with F|F
  · exact .inl ⟨F.trans R,L⟩
  · refine .inr ⟨F.trans_eq R,?_⟩
    by_contra! B
    have X := actN_fix (a:=g) B
    have Y := T 1
    rw [X] at Y
    omega

#print axioms collapse
#print axioms middle_one_row
#print axioms middle_one_row_cases

end LogicUnity.CrossRepo.DotWitnessReverseShellCollapse

