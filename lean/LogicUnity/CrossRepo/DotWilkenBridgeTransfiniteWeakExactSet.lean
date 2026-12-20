import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakFull
import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootSolved
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictArithmetic

namespace LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakExactSet
open Ordinal Order Wilken2021 OriginalProblems.Patterns
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightThetaSvo hiding O
open FiniteArityVeblen (Sec V LexLt V_pad base_fixes V_lt_svo)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open RnTernaryVeblen
open DotWilkenBridgeSecondTowerTheta (Ω point point_eps arg arg_poly point_exact_theta point_lt_smallVeblen)
open DotWilkenBridgeNativeSecondTower (G G_normal)
open DotWilkenBridgeStrictRoomOvershootSolved DotWilkenBridgeStrictRoomCore
open DotWilkenBridgeSecondStrictArithmetic
open DotWilkenBridgeFirstRestartUpper
open DotWilkenBridgeTransfiniteWeakFull DotWilkenBridgeTransfiniteWeakArithmetic
open DotWilkenBridgeWeakCycleOrder DotWilkenBridgeTransfiniteWeakOrder
open DotWilkenBridgeTransfiniteStrictArithmetic DotWilkenBridgeNextCycleArithmetic
open DotWilkenBridgeStrictRoomOvershootArithmetic DotWilkenBridgeStrictRoomOrder
open RnCarlsonRow2Recurrence Wilken2021W43CanonicalLambda
open DotWilkenHeight Wilken2021W22Witness
open private omega_lt_epsilon from LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerTheta
open private d arg_step arg_closed iota_d_shift iota_omega_shift chi_mark_mul_omega from
  LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
noncomputable section
set_option maxHeartbeats 2500000

theorem repaired_mu_lt_cycle_of_coefficient_lt {b : O} (E : IsEps b)
  (bi : b<oneInf stdΩ) (B : argD stdΩ b<d) :
  muBase 1 b<b^ω := by
  let L := stdLadder
  let M := baseLadder (.inr E)
  have I : baseΩ b 0<oneInf stdΩ := by rwa [baseΩ_zero]
  have bI : b < infOp 1 := by rwa [infOp_one]
  have b1 := one_lt_of_eps E
  have H : IsTheta0 stdΩ b := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) b1.le bI
  have nz := Wilken2021W43CanonicalLambda.epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) E b1
    (by simpa only [baseΩ_one] using H)
  rw [baseΩ_one] at nz
  have U : (ω:O)^(b*ω)=b^ω := by rw [opow_mul,E]
  obtain ⟨n,T⟩ := iota_d_shift E bi
  have lo : stdΩ 0≤baseΩ b 0 := by rw [stdΩ_zero,baseΩ_zero]; exact b1.le
  have tr : TRestr stdΩ (baseΩ b 0) (argD stdΩ b) := by
    simpa only [baseΩ_zero] using argD_mem_TRestr L H
  have J := (iotaT_lt_iff L M I lo tr (T.tsub L M I)).2 B
  rw [iotaT_eq L M I T] at J
  obtain ⟨x,k,_,_,F,G⟩ := mu_normal L M (baseΩ_zero b) H nz
  rw [F] at J
  have F' : x+(k:O)<b*ω := (mul_lt_mul_iff_right₀ b1.pos).1 J
  have W : IsSuccLimit (b*ω) := isSuccLimit_mul_left
    (E ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow b1.pos) omega0_pos
  have J' : x+((k+chi (baseΩ b) x:ℕ):O)<b*ω := by
    rw [Nat.cast_add,←add_assoc]
    have C : (↑(chi (baseΩ b) x):O)≤1 := by exact_mod_cast chi_le_one (Ω:=baseΩ b) x
    exact (add_le_add_right C _).trans_lt (W.add_one_lt F')
  rw [muBase,baseΩ_one,G,←U]
  exact (isNormal_opow one_lt_omega0).strictMono J'

theorem repaired_weak_carrier_is_on_G_below_second_coefficient {b : O}
    (E : IsEps b) (BS : b<secondCoefficientPoint) (S : b^ω≤muBase 1 b) :
    b∈Set.range G := by
  have BW := BS.trans (second_coefficient_lt_BHO.trans (towerID_lt_W 1))
  have BI : b < infOp 1 := by rwa [infOp_one]
  have B1 := one_lt_of_eps E
  have H : IsTheta0 stdΩ b := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) B1.le BI
  obtain ⟨bd,_,bv⟩ := H.spec stdLadder
  have Dd : arg2<thetaLimSup stdΩ 1 := arg2_in_domain.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have T : thetaLim stdΩ 0 arg2=secondCoefficientPoint := by
    rw [thetaLim_eq stdLadder (by decide) arg2_in_domain,second_coefficient_exact_theta]
  have C : UpperClosed stdΩ 0 arg2 := by rw [arg2]; exact .sum arg_closed (.omega stdLadder (by decide))
  have ST := UpperClosed.star_le stdLadder C (TLim_mono stdLadder (C.tlimZero stdLadder) 1 (by decide))
  have K := (thetaLim_lt_thetaLim_iff stdLadder bd Dd).1 (bv.trans_lt (BS.trans_eq T.symm))
  have L := (K.resolve_right (fun X=>B1.not_ge (bv.symm.trans_le (X.trans ST)))).1
  have A0 : argD stdΩ b<arg+Ω := (le_self_add.trans (argD_add_argE b).le).trans_lt L
  have AD : argD stdΩ b≤arg := by
    let i := Ω*ω+1
    have I : arg=Ω*i := by rw [arg_step,d,mul_add_one]
    obtain ⟨k,K⟩ := (lvl_dvd 0 (arg0 stdΩ b) : Ω∣argD stdΩ b)
    by_contra! G
    have Q : i<k := (mul_lt_mul_iff_right₀ (stdLadder.pos 1)).1 (by rw [←I,←K]; exact G)
    have R := mul_le_mul_right (add_one_le_of_lt Q) Ω
    rw [mul_add_one,←I,←K] at R
    exact A0.not_ge R
  have Q : argD stdΩ b=d ∨ argD stdΩ b=arg := by
    rcases AD.lt_or_eq with LT|EQ
    · have D : argD stdΩ b≤d := by
        let i := Ω*ω
        obtain ⟨k,K⟩ := (lvl_dvd 0 (arg0 stdΩ b) : Ω∣argD stdΩ b)
        by_contra! G
        have Q : i<k := (mul_lt_mul_iff_right₀ (stdLadder.pos 1)).1 (by
          change Ω*i<Ω*k
          rw [←K]; exact G)
        have R := mul_le_mul_right (add_one_le_of_lt Q) Ω
        rw [mul_add_one,←K] at R
        exact (LT.trans_eq arg_step).not_ge R
      exact Or.inl (D.eq_of_not_lt fun X=>(repaired_mu_lt_cycle_of_coefficient_lt E BW X).not_ge S)
    · exact Or.inr EQ
  have BX : b<Ω := BS.trans (second_coefficient_lt_svo.trans svo_lt_Ω₁)
  have SP := argD_add_argE (Ω:=stdΩ) b
  have XE : argE stdΩ b < Ω := (argE_lt_self stdLadder H).trans BX
  have BV : thetaLim stdΩ 0 (arg0 stdΩ b)=b := bv
  have poly_result (c : O) (cΩ : c<Ω) (F : arg0 stdΩ b=poly [ω,c] (argE stdΩ b)) :
      b∈Set.range (V (ω^·) [ω,c]) := by
    have Co : ∀ t∈([ω,c] : List O),t<Ω := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro _ (rfl|rfl)
      · exact omega0_lt_Ω₁
      · exact cΩ
    have AA : arg0 stdΩ b<thetaSup stdΩ 2 1 := by
      rw [F]
      exact ((poly_lt_opow_omega Co XE).trans
        ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)).trans
          (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)
    have PB : theta stdΩ 2 0 (poly [ω,c] (argE stdΩ b))=b := by
      rw [←F,←thetaLim_eq stdLadder (by decide) AA]; exact BV
    rw [←PB]
    exact (theta_poly_in_range_above_residue Co XE ⟨ω,by simp,omega0_ne_zero⟩).1
  rcases Q with Q|Q
  · obtain ⟨i,I⟩ := poly_result 0 Ω₁_pos (by rw [←SP,Q,ordinary_arg_poly])
    exact ⟨i,(ordinary_branch_V i).trans I⟩
  · obtain ⟨i,I⟩ := poly_result 1 one_lt_Ω₁ (by rw [←SP,Q,transfinite_strict_arg_poly])
    have J := (strict_branch_V i).trans I
    exact ⟨b,by rw [←J,deriv_fp G_normal]⟩

theorem native_repaired_weak_threshold_iff {R : Rows} (hR : presents (·≤2) false R)
    {b : O} (E : IsEps b) (B : b≤secondCoefficientPoint) :
    b^ω≤muVal R b ↔ b^ω≤muBase 1 b := by
  have A := B.trans (first_native_overshoot_is_second_coefficient hR).1.1.1
  constructor
  · intro S
    exact S.trans_eq (weak_carrier_common_kappa_mu_nu hR B ⟨A,E,S⟩).2.1
  · intro S
    rcases B.lt_or_eq with B|rfl
    · obtain ⟨i,rfl⟩ := repaired_weak_carrier_is_on_G_below_second_coefficient E B S
      exact (G_weak_through_second_coefficient hR
        (G_normal.strictMono.le_apply.trans B.le)).2.2
    · exact (first_native_overshoot_is_second_coefficient hR).1.1.2.2.le

#print axioms native_repaired_weak_threshold_iff
#print axioms repaired_weak_carrier_is_on_G_below_second_coefficient
end
end LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakExactSet
