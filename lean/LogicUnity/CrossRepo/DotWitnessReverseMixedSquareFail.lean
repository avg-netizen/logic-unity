import LogicUnity.CrossRepo.DotWitnessReverseMixedSquare
import LogicUnity.CrossRepo.DotWitnessReversePairResidue
import LogicUnity.CrossRepo.RoadStem256
import Proofs.III25.CandidateTableComplete
import LogicUnity.CrossRepo.RealizeTapePointwiseFour

namespace LogicUnity.CrossRepo.DotWitnessReverseMixedSquareFail

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open AppMovingObserver (evalL_residue)
open RealizeTapePointwise.Four (small_period)
open RealizeTapePointwise (numeral_at generator_small)
open Proofs.III25
open RoadStem256 (W w14 succ_act)
open RoadWitnessRigid (same_residue bit_clear)
open DotWitnessReversePairResidue (critical_pair_residue_iff)
open DotWitnessReverseMixedSquare (Pair MixedSquare)

private theorem pair13 : Pair 17 0 1 (W 13) := by
  exact (critical_pair_residue_iff (by decide) (by decide)).mpr
    ((shiftWord_eval 2 12).trans (by decide))

private theorem pair1 : Pair 17 0 1 .gen := by
  obtain ⟨C,A,_,_,_⟩ := generator_small (show 9 ≤ 17 by decide)
  exact ⟨C,A⟩

private theorem mixed13 : evalL 17 (.dot (W 13) .gen) = 14 := by
  change evalL 17 (shiftWord 13) = 14
  exact numeral_at (by decide : 0 < 14) (by decide : 14 ≤ 2^17)

private theorem mid13 : actN 17 (W 13) 1 = 4 := by
  have B := succ_act (N:=17) (n:=13) (by decide) 0
  rw [pair13.2,pair1.2,(w14 (N:=17) le_rfl).2.1] at B
  exact B.symm

private theorem trace13 : actN 17 (W 13) 2 = 16 := by
  obtain ⟨_,_,gen1,_,_⟩ := generator_small (show 9 ≤ 17 by decide)
  have A := succ_act (N:=17) (n:=13) (by decide) 1
  have B := succ_act (N:=17) (n:=13) (by decide) 0
  rw [pair13.2,pair1.2,(w14 (N:=17) le_rfl).2.1] at B
  rw [←B,gen1,(w14 (N:=17) le_rfl).2.2.2] at A
  exact A.symm

private theorem square13_not14 : value (2^17) 13 13 ≠ 14 := by
  intro E
  have p13 : (0:ℕ) < 13 := by decide
  have n13 : (13:ℕ) < 2^17 := by decide
  obtain ⟨p,_,P⟩ := exists_first_hit p13 n13
  have D12 : p ∣ 12 := (hits_first_iff_dvd p13 n13 P p13 n13.le).mp E
  have DN := (topColumn_iff_periods_dvd (2^17)).mp (dyadic_top 17) _ _ p13 n13.le P
  have D4 : p ∣ 2^2 := (show Nat.gcd 12 (2^17) = 2^2 by decide) ▸ Nat.dvd_gcd D12 DN
  have ER : evalL 17 (W 13) = 13 := numeral_at p13 n13.le
  have F := action_zero (ER.symm ▸ P) 2
  have A := (sigN_zero (.dot (W 13) (dyadic 2)) (show 17 ≤ 17 from le_rfl)).mp (F.mpr D4)
  change 17 ≤ actN 17 (W 13) 2 at A
  rw [trace13] at A
  omega

private theorem cell {a b v : ℕ} (A : 0<a) (AN : a≤16) (B : 0<b) (BN : b≤16)
    (H : readTable 16 (candidateRows 16) a b = some v) : value 16 a b = v :=
  Option.some.inj ((candidateRows_lookup A AN B BN).symm.trans H)

set_option maxRecDepth 30000 in
private theorem finite_filter (z : ℕ) (Z : z < 14) (R : PositiveResidue 4 z = 1)
    (E : value 16 z z = 14) : z = 13 := by
  have A : value 16 1 1 = 2 := cell (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have B : value 16 5 5 = 6 := cell (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have C : value 16 9 9 = 10 := cell (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  interval_cases z <;> first | rfl | contradiction | (simp only [A,B,C] at E; omega)

/-- Already at height 17 exact mixed-square closure is false for the genuine
critical pair 0 → 1. This does not decide the restricted pair 4 → 256,
nor the weaker requirement of agreement at only two action inputs. -/
theorem fails_at_17 : ¬ MixedSquare 17 0 1 := by
  intro Close
  obtain ⟨z,C,E⟩ := Close (W 13) .gen pair13 pair1
  rw [mixed13] at E
  let a := evalL 17 z
  have Pos : 0 < a := (evalL_range _ _).1
  have U : a ≤ 2^17 := (evalL_range _ _).2
  have NonTop : a ≠ 2^17 := by
    intro A
    have H := (sigN_zero z (show 17 ≤ 17 from le_rfl)).mp A
    have I := C.1
    omega
  have L : a < 14 := by
    have B := active_application_depth (a := z) (b := z) NonTop
    rw [E] at B
    change 2^17-14 < 2^17-a at B
    omega
  have CR := (critical_pair_residue_iff (w:=z) (show 0<1 by decide) (show 1<17 by decide)).mp C
  have R := (evalL_residue (show 2≤17 by decide) z).trans CR
  have A : evalL 4 z = a :=
    (evalL_residue (show 4≤17 by decide) z).symm.trans (positiveResidue_identity Pos (by omega))
  have B : evalL 4 (.dot z z) = 14 :=
    (evalL_residue (show 4≤17 by decide) (.dot z z)).symm.trans
      ((congrArg (PositiveResidue (2^4)) E).trans (by decide))
  change value 16 (evalL 4 z) (evalL 4 z) = 14 at B
  rw [A] at B
  have Y := finite_filter a L R B
  change value (2^17) a a = 14 at E
  rw [Y] at E
  exact square13_not14 E

/-- The 0 → 1 → 4 → 16 orbit cannot be realized at height 17.
After the small residue check, a general cap-17 period bound eliminates all
larger agreeing numerals at once; there is no enumeration of height-17 words. -/
theorem no_short_orbit (z : LTerm) (C : Pair 17 0 1 z)
    (Z1 : actN 17 z 1 = 4) (Z4 : actN 17 z 4 = 16) : False := by
  let a := evalL 17 z
  have Pos : 0 < a := (evalL_range _ _).1
  have Low : a < 65536 := bit_clear (by decide : 16 < 17) Z4 (by decide)
  have R : PositiveResidue 4 (evalL 4 z) = 1 := by
    exact (evalL_residue (show 2≤4 by decide) z).trans
      ((critical_pair_residue_iff (w:=z) (show 0<1 by decide) (show 1<17 by decide)).mp C)
  have Z14 : actN 4 z 1 = 4 := by rw [actN_project (show 4≤17 by decide),Z1,min_self]
  have E := (sigN_zero (.dot z (dyadic 1)) (show 4≤4 from le_rfl)).mpr Z14.ge
  change value 16 (evalL 4 z) (evalL 4 (dyadic 1)) = 16 at E
  rw [dyadic_eval,show PositiveResidue (2^4) (2^1)=2 by decide] at E
  have Small : evalL 4 z = 13 := by
    have B := (evalL_range 4 z).2
    have A1 : value 16 1 2 = 12 := cell (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    have A5 : value 16 5 2 = 8 := cell (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    have A9 : value 16 9 2 = 12 := cell (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    generalize evalL 4 z = d at R E B ⊢
    interval_cases d <;> first | rfl | contradiction | (simp only [A1,A5,A9] at E; omega)
  have AR : PositiveResidue 16 a = 13 :=
    (evalL_residue (show 4≤17 by decide) z).trans Small
  have AM : a % 16 = 13 := by
    unfold PositiveResidue at AR
    omega
  rcases le_or_gt a 16 with B|B
  · have A13 : evalL 17 z = 13 := by change a = 13; omega
    have W13 : evalL 17 (W 13) = 13 := numeral_at (by decide : 0<13) (by decide)
    have E := (same_residue (A13.trans W13.symm)).2 4
    have F := actN_project (show 17≤257 by decide) (W 13) 4
    have W : actN 257 (W 13) 4 = 256 := RoadStem256.left_powers.2.2
    rw [Z4,F,W] at E
    omega
  · have E := small_period B Low (show 0<a%16 by omega) (show a%16<15 by omega)
    have G := (sigN_zero (.dot z (dyadic 4)) (show 17≤17 from le_rfl)).mp
      (show evalL 17 (.dot z (dyadic 4)) = 2^17 from by
        change value (2^17) a (evalL 17 (dyadic 4)) = 2^17
        rw [dyadic_eval,show PositiveResidue (2^17) (2^4)=16 by decide]
        exact E)
    change 17 ≤ actN 17 z 4 at G
    omega

/-- The mixed product has no diagonal representative even when we ask
to preserve only its two relevant action observations, not its whole residue. -/
theorem observation_failure :
    ∃ x y, Pair 17 0 1 x ∧ Pair 17 0 1 y ∧
      ¬ ∃ z, Pair 17 0 1 z ∧
        actN 17 (.dot z z) 1 = actN 17 (.dot x y) 1 ∧
        actN 17 (.dot z z) 4 = actN 17 (.dot x y) 4 := by
  refine ⟨W 13,.gen,pair13,pair1,?_⟩
  rintro ⟨z,Z,A,B⟩
  obtain ⟨_,_,G,_,_⟩ := generator_small (show 9≤17 by decide)
  have A' := actN_app 17 (W 13) .gen 0
  have B' := actN_app 17 (W 13) .gen 1
  rw [pair13.2,pair1.2,mid13] at A'
  rw [mid13,G,trace13] at B'
  have Z1 := actN_app 17 z z 0
  rw [Z.2,A,A'] at Z1
  have Z4 := actN_app 17 z z 1
  rw [←Z1,B,B'] at Z4
  exact no_short_orbit z Z Z1.symm Z4.symm

#print axioms fails_at_17
#print axioms no_short_orbit
#print axioms observation_failure

end LogicUnity.CrossRepo.DotWitnessReverseMixedSquareFail
