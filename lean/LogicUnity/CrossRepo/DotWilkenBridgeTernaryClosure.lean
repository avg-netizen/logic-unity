import LogicUnity.CrossRepo.DotWilkenBridgeTernaryFinite
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryNu

namespace LogicUnity.CrossRepo.DotWilkenBridgeTernaryClosure
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A)
open DotWilkenBridgeTernaryFinite
open Wilken2021W22Witness
open Wilken2021W26PrincipalComponents (nu_fiber)
open Wilken2021W37FullLocalNu (fullNu fullNu_principal)
open Wilken2021W54TrackingEvaluation
open Wilken2021W26PrincipalComponents hiding O
open Wilken2021W45FirstSegmentKappaDepth
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W40ReferencePolicy (reference_policy)
open Wilken2021W69LocalMultipleKappa (local_finite_multiples)
open Wilken2021W37FullLocalNu (fullNu_successor depthOffset queried dualAt)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeHighStarts
open HeightThetaGammaZero (theta_std_two_one_Omega1)
open HeightStopsTernaryVeblen (theta_std_two_zero_opow_two_mul_nat)
open HeightThetaSvo (omega0_lt_Ω₁ bigTheta_std_two_three_one)
open RnTernaryVeblen (sec_lt_phiOmega00)

private theorem argClosed (n : ℕ) : UpperClosed stdΩ 0 (arg n) := by
  have B : stdΩ 1<dom stdΩ 2 1 := by
    rw [dom,if_neg (by decide : ¬ 1+1<(2:ℕ))]
    exact stdLadder.lt_succ 1
  have K := (thetaLim_eq_of_lt_dom stdLadder (by decide : (1:ℕ)<2) B).trans
    theta_std_two_one_Omega1
  have C : UpperClosed stdΩ 0 (Ω*Ω) := by
    change UpperClosed stdΩ 0 (stdΩ 1*stdΩ 1)
    rw [←K]
    exact .theta (by decide) ((stdLadder.lt_succ 1).trans (Omega_lt_thetaLimSup stdLadder 1))
      (UpperClosed.omega stdLadder (by decide))
  have M (m : ℕ) : UpperClosed stdΩ 0 ((Ω*Ω)*(m:O)) := by
    induction m with
    | zero => rw [Nat.cast_zero,mul_zero]; exact .small zero_le
    | succ m IH => rw [Nat.cast_succ,mul_add_one]; exact .sum IH C
  simpa only [arg,mul_assoc] using M (n+1)

private theorem argTheta (n : ℕ) : thetaLim stdΩ 0 (arg n)=α n ∧ arg n<thetaLimSup stdΩ 1 := by
  have E : arg n=Ω^((2:O))*((n+1:ℕ):O) := by
    change Ω*(Ω*((n+1:ℕ):O))=Ω^((2:O))*((n+1:ℕ):O)
    rw [show (2:O)=1+1 by norm_num,opow_add,opow_one,mul_assoc]
  have dB : arg n<Ω^Ω := by
    rw [E]
    have h : (2:O)+1<Ω := (natCast_lt_omega0 3).trans omega0_lt_Ω₁
    have B : Ω^(2:O)*((n+1:ℕ):O)<Ω^((2:O)+1) := by
      rw [opow_add_one]
      exact (Ordinal.isNormal_mul_right (opow_pos _ (stdLadder.pos 1))).strictMono
        ((natCast_lt_omega0 (n+1)).trans omega0_lt_Ω₁)
    exact B.trans ((opow_lt_opow_iff_right (stdLadder.one_lt 0)).2 h)
  have H : arg n<thetaSup stdΩ 2 1 :=
    dB.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)
  exact ⟨by rw [thetaLim_eq stdLadder (by decide) H,E]; exact theta_std_two_zero_opow_two_mul_nat n,
    H.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)⟩


/-- Below a named upper-only ternary anchor, the arithmetic
immediate argument window cannot cross that anchor. This is a
comparison of θ values, not an assumed global monotonicity of θ. -/
theorem alphaPlus_lt_finite_ternary (n : ℕ) {b : O}
    (bp : IsAddPrincipal b) (b1 : 1<b) (ba : b<α n) :
    alphaPlus stdΩ b<α n := by
  let L := stdLadder
  have ai : α n < infOp 1 := by rw [infOp_one]; exact (finite_ternary_arg n).2
  have H : IsTheta0 stdΩ b := by
    have Q := evalTheta (.inl rfl : IsE1 (1:O)) bp b1.le (ba.trans ai)
    simpa only [baseΩ_one] using Q
  obtain ⟨bd,bt,bv⟩ := H.spec L
  obtain ⟨av,ad⟩ := argTheta n
  have T := (argClosed n).tlimZero L
  have star := UpperClosed.star_le L (argClosed n) (TLim_mono L T 1 (by decide))
  have arg_lt : arg0 stdΩ b<arg n := by
    have C := (thetaLim_lt_thetaLim_iff L bd ad).1 (bv.trans_lt (ba.trans_eq av.symm))
    exact (C.resolve_right (fun X => b1.not_ge (bv.symm.trans_le (X.trans star)))).1
  have Lim : Order.IsSuccLimit (arg n) := by
    change Order.IsSuccLimit (Ω*(Ω*((n+1:ℕ):O)))
    apply Ordinal.isSuccLimit_mul_left
    · rw [Ordinal.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
      exact ⟨(L.pos 1).ne',fun i h => by rw [Order.succ_eq_add_one]; exact L.add_one_lt h⟩
    · exact mul_pos (L.pos 1) (by exact_mod_cast Nat.succ_pos n)
  have dt : arg0 stdΩ b+1<arg n := Lim.add_one_lt arg_lt
  have one : (1:O)<stdΩ 1 := L.one_lt 0
  have r := starLim_add_le (m:=0) L (TLim_mono L bt 1 (by decide)) (TLim.lowΩ one)
  have s : starLim stdΩ 0 (arg0 stdΩ b+1)<α n := r.trans_lt (max_lt
    (lt_trans (starLim_lt_thetaLim L bd) (bv.trans_lt ba))
    ((starLim_le_self L (TLim.lowΩ one) one).trans_lt (b1.trans ba)))
  exact (thetaLim_lt_of_lt L (dt.trans ad) ad dt (s.trans_eq av.symm)).trans_eq av

theorem wilken_caps_lt_finite_ternary (n : ℕ) {b : O}
    (be : IsEps b) (ba : b<α n) :
    lambdaOp stdΩ (baseΩ b) b<α n ∧ muBase 1 b<α n := by
  have b1 := one_lt_of_eps be
  have ai : α n < infOp 1 := by rw [infOp_one]; exact (finite_ternary_arg n).2
  have H := evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ be) b1.le (ba.trans ai)
  have P := alphaPlus_lt_finite_ternary n (epsP₁₉ be) b1 ba
  have L := lambdaOp_lt_alphaPlus' (baseLadder (.inl rfl : IsE1 (1:O))) (baseLadder (.inr be))
    (baseΩ_zero b) H
  have M := (evalMuBounds (.inl rfl : IsE1 (1:O)) be b1 (ba.trans ai)).1
  simp only [baseΩ_one] at L M
  exact ⟨L.trans P,M.trans P⟩

set_option pp.fullNames true in
#print axioms alphaPlus_lt_finite_ternary
set_option pp.fullNames true in
#print axioms wilken_caps_lt_finite_ternary

/-- All native and arithmetic caps below the first ternary limit
remain strictly below it. This does not compare their exact values. -/
theorem all_caps_closed_below_ternary_limit {R : Rows} (hR : presents (·≤2) false R)
    {b : O} (ep : IsEps b) (bl : b<RnTernaryVeblen.phiOmega00) :
    lambdaOp stdΩ (baseΩ b) b<RnTernaryVeblen.phiOmega00 ∧
    muBase 1 b<RnTernaryVeblen.phiOmega00 ∧
    muVal R b<RnTernaryVeblen.phiOmega00 ∧ lhVal b<RnTernaryVeblen.phiOmega00 := by
  have j : b<⨆ n : ℕ, RnTernaryVeblen.sec n 0 := RnTernaryVeblen.phiOmega00_eq_iSup ▸ bl
  obtain ⟨m,h⟩ := Ordinal.lt_iSup_iff.1 j
  cases m with
  | zero =>
    have z : RnTernaryVeblen.sec 0 0=1 := by rw [RnTernaryVeblen.sec_zero_eq,RnTernaryVeblen.F,opow_zero]
    rw [z] at h
    exact ((one_lt_of_eps ep).trans h).false.elim
  | succ m =>
    have E : b<α m := h
    have T := sec_lt_phiOmega00 (m+1)
    have C := wilken_caps_lt_finite_ternary m ep E
    have N := HeightStopsTernaryVeblen.mu_wall_band_closed_of_eps_lt_phiOmega00 hR bl ep
    have P := HeightStopsTerminalCaps.nextEps_le_of_lt_eps E (finite_ternary_fixed m)
    exact ⟨C.1.trans T,C.2.trans T,(N.1.trans_le P).trans T,(N.2.1.trans_le P).trans T⟩

set_option pp.fullNames true in
#print axioms all_caps_closed_below_ternary_limit
end LogicUnity.CrossRepo.DotWilkenBridgeTernaryClosure
