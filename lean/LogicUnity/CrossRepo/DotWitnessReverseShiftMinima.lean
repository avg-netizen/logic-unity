import LogicUnity.CrossRepo.DotWitnessReverseShiftWindow
import Proofs.III25.CandidateTableComplete

namespace LogicUnity.CrossRepo.DotWitnessReverseShiftMinima

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open AppMovingObserver (evalL_residue)
open Proofs.III25 RealizeTapePointwise
open RoadWitnessRigid (same_residue bit_clear)
open DotWitnessReversePairResidue (critical_pair_residue_iff)
open DotWitnessReverseMixedSquare (Pair)
open DotWitnessReverseShiftWindow (onto signature action)

private theorem cell4 {a b v : ℕ} (A : 0<a) (AN : a≤16) (B : 0<b) (BN : b≤16)
    (H : readTable 16 (candidateRows 16) a b = some v) : value 16 a b = v :=
  Option.some.inj ((candidateRows_lookup A AN B BN).symm.trans H)

set_option maxRecDepth 30000 in
private theorem no_short_base {z : LTerm} (P : Pair 4 0 1 z) (F : actN 4 z 2 = 3) : False := by
  let c := evalL 4 z
  have G : c < 8 := bit_clear (by decide : 3<4) F (by decide)
  have R : PositiveResidue 4 c = 1 :=
    (evalL_residue (show 2≤4 by decide) z).trans ((critical_pair_residue_iff
      (show 0<1 by decide) (show 1<4 by decide)).mp P)
  have CP : 0 < c := (evalL_range _ _).1
  have T : value 16 c 4 = 16 := by
    have A : value 16 1 4 = 16 := cell4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    have B : value 16 5 4 = 16 := cell4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    generalize c = d at G R CP ⊢
    interval_cases d <;> first | exact A | exact B | contradiction
  have N : evalL 4 (.dot z (dyadic 2)) = 2^4 := by
    change value 16 c (evalL 4 (dyadic 2)) = 16
    rw [dyadic_eval,show PositiveResidue (2^4) (2^2)=4 by decide]
    exact T
  have M := (sigN_zero (.dot z (dyadic 2)) (show 4≤4 from le_rfl)).mp N
  change 4 ≤ actN 4 z 2 at M
  rw [F] at M
  omega

/-- Shifted adjacent-pair orbit minima: every realizing word, not just a
transported member of a chosen family, obeys the two sharp bounds. -/
theorem bounds {a N r p : ℕ} (R : Returns a 0) (K : 4 ≤ a) (z : LTerm)
    (L : p < N) (Z : Pair N a (a+1) z) (A : actN N z (a+1) = r)
    (B : actN N z r = p) : a+2 ≤ r ∧ a+4 ≤ p := by
  have P : r < N := by
    have L1 := (sigN_le N (z.dot (dyadic (a+1))))
    change actN N z (a+1) ≤ N at L1
    rw [A] at L1
    refine lt_of_le_of_ne L1 ?_
    intro E
    have X := actN_cap N z
    rw [E] at B
    omega
  have AN : a+1 < N := by
    by_contra! U
    have V := actN_sat U z
    rw [A] at V
    omega
  have JR := actN_strict_active (a := z) (show a<a+1 by omega) (Z.2.symm ▸ AN)
  have JP := actN_strict_active (a := z) (show a+1<r by rw [Z.2,A] at JR; exact JR)
    (A.symm ▸ P)
  rw [Z.2,A] at JR
  rw [A,B] at JP
  refine ⟨by omega,?_⟩
  by_contra! Fail
  have ER : r = a+2 := by omega
  have EP : p = a+3 := by omega
  have LE : a+4 ≤ N := by omega
  have C : Pair (a+4) a (a+1) z := by
    constructor
    · rw [sigN_project LE,Z.1,min_eq_right (by omega)]
    · rw [actN_project LE,Z.2,min_eq_right (by omega)]
  have F : actN (a+4) z (a+2) = a+3 := by
    rw [actN_project LE,←ER,B,EP,min_eq_right (by omega)]
  obtain ⟨w,W⟩ := onto R K C.1.ge
  obtain ⟨S,M⟩ := same_residue W
  rw [signature R K,C.1] at S
  have A0 := M a
  have A2 := M (a+2)
  have T0 := action R K w 0 (by decide)
  simp only [Nat.add_zero] at T0
  rw [T0,C.2] at A0
  rw [action R K w 2 (by decide),F] at A2
  exact no_short_base (z:=w) ⟨by omega,by omega⟩ (by omega)

theorem attains {a : ℕ} (R : Returns a 0) (K : 5 ≤ a) :
    ∃ w, Pair (a+5) a (a+1) w ∧ actN (a+5) w (a+1) = a+2 ∧
      actN (a+5) w (a+2) = a+4 := by
  obtain ⟨S,A,B,C,_⟩ := generator_small (N:=9) (by decide)
  have s := sigN_project (show 5≤9 by decide) LTerm.gen
  have a0 := actN_project (show 5≤9 by decide) LTerm.gen 0
  have a1 := actN_project (show 5≤9 by decide) LTerm.gen 1
  have a2 := actN_project (show 5≤9 by decide) LTerm.gen 2
  rw [S] at s
  rw [A] at a0
  rw [B] at a1
  rw [C] at a2
  have t0 := action R K LTerm.gen 0 (by decide)
  simp only [Nat.add_zero] at t0
  refine ⟨.dot (jumpWord a) .gen,⟨?_,by rw [t0,a0]; rfl⟩,?_,?_⟩
  · rw [signature R K,s]; rfl
  · rw [action R K _ 1 (by decide),a1]; rfl
  · rw [action R K _ 2 (by decide),a2]; rfl

#print axioms bounds
#print axioms attains

end LogicUnity.CrossRepo.DotWitnessReverseShiftMinima

