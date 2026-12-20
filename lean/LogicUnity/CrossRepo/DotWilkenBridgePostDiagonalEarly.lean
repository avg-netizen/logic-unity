import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalComparison
import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapComparison
import LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero

namespace LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalEarly
open Ordinal Order Wilken2021 OriginalProblems.Patterns
open scoped Classical Ordinal
open DotAnswerCoreWall (O)
open HeightThetaSvo hiding O
open DotWilkenHeight Wilken2021W22Witness RnCarlsonRecurrence RnCarlsonRow2Recurrence
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open DotWilkenBridgeSecondTowerTheta (Ω)
open DotWilkenBridgePostDiagonalComparison DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth RnKappaRecursion
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero secOmegaSucc_eps secOmegaSucc_exact_theta secOmegaSucc_lt_svo poly_two_zero)
open private omega_lt_svo omega_dvd_Omega IT_Omega_mul_omega_add_Omega from
  LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open WilkenBridgeRelativeGammaZero (thetaLim_one_Omega1_of_ladder)
open private starLim_zero_Omega1_sq_of_ladder from
  LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero
open private d d_expr from LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
open private restrPrefix from LogicUnity.CrossRepo.Wilken2021MuNormal
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5200000

def postArg (n : ℕ) : O := Ω*(Ω*ω+Ω+(n:O))

theorem post_arg_poly (n : ℕ) : postArg n=poly [ω+1,(n:O)] 0 := by
  rw [poly_two_zero]
  simp only [postArg,show (2:O)=1+1 from one_add_one_eq_two.symm,opow_add,opow_one,mul_add,mul_one,mul_assoc]

theorem post_arg_domain (n : ℕ) : postArg n<thetaSup stdΩ 2 1 := by
  rw [post_arg_poly]
  have C : ∀ c∈([ω+1,(n:O)] : List O),c<Ω := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact stdLadder.add_one_lt omega0_lt_Ω₁
    · exact (natCast_lt_omega0 n).trans omega0_lt_Ω₁
  have P := (poly_lt_opow_omega C Ω₁_pos).trans ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
  exact P.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)

theorem post_arg_theta (n : ℕ) : thetaLim stdΩ 0 (postArg n)=postLandmark n := by
  have E : IsEps (postLandmark n) := secOmegaSucc_eps (n:O)
  have D : (n:O)<postLandmark n := (natCast_lt_omega0 n).trans_le (omega0_le_of_opow_self E)
  have WS : postLandmark n<smallVeblenOrdinal := secOmegaSucc_lt_svo ((natCast_lt_omega0 n).trans omega_lt_svo)
  rw [thetaLim_eq stdLadder (by decide) (post_arg_domain n),post_arg_poly,poly_two_zero]
  exact secOmegaSucc_exact_theta D WS

theorem repaired_post_cap_strictly_smaller_before_landmark {n : ℕ} {b : O}
    (E : IsEps b) (B : b<postLandmark n) : muBase 1 b<postPower b n := by
  let w := postLandmark n
  let L := stdLadder
  let M := baseLadder (.inr E)
  have WS : w<smallVeblenOrdinal := secOmegaSucc_lt_svo ((natCast_lt_omega0 n).trans omega_lt_svo)
  have wI : w < infOp 1 := by rw [infOp_one]; exact WS.trans svo_lt_oneInf
  have bI := B.trans wI
  have bT : IsTheta0 stdΩ b := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O))
      (epsP₁₉ E) (one_lt_of_eps E).le bI
  obtain ⟨bd,_,bv⟩ := bT.spec L
  have wd : postArg n<thetaLimSup stdΩ 1 := (post_arg_domain n).trans_le
    (Ordinal.le_iSup (fun k=>thetaSup stdΩ (k+2) 1) 0)
  have DC : UpperClosed stdΩ 0 d := by
    rw [←d_expr]
    exact .theta (by decide)
      ((stdLadder.add_one_lt (stdLadder.lt_succ 1)).trans (Omega_lt_thetaLimSup stdLadder 1))
      (.sum (UpperClosed.omega stdLadder (m:=0) (k:=1) (by decide)) (.small le_rfl))
  have TLow : TLim stdΩ 1 d := TLim_mono L (DC.tlimZero L) 1 (by decide)
  have starLo : starLim stdΩ 0 d≤1 := UpperClosed.star_le L DC TLow
  have Sq : TLim stdΩ 1 (Ω*Ω) := by
    rw [show Ω*Ω=thetaLim stdΩ 1 Ω from (thetaLim_one_Omega1_of_ladder L).symm]
    have T : TLim stdΩ 1 Ω := by
      change TLim stdΩ 1 (stdΩ 1)
      rw [←thetaLim_zero L 1]
      exact .high le_rfl (L.pos 3) (.lowΩ (L.pos 1))
    exact .high le_rfl ((L.lt_succ 1).trans (L.lt_succ 2)) T
  have starSq : starLim stdΩ 0 (Ω*Ω)=0 := starLim_zero_Omega1_sq_of_ladder L
  have Tin : (n:O)<b := (natCast_lt_omega0 n).trans_le (omega0_le_of_opow_self E)
  have Tail := WilkenBridgeRelativeGammaZero.omega1_mul_tlim_and_starLim
    (.inl rfl : IsE1 (1:O)) (Tin.trans bI)
  rw [baseΩ_one] at Tail
  have Mid : starLim stdΩ 0 (d+Ω*Ω)≤1 := (starLim_add_le L TLow Sq).trans
    (max_le starLo (starSq.trans_le zero_le))
  have ws : starLim stdΩ 0 (postArg n)<b := by
    rw [postArg,mul_add,mul_add,←show d=Ω*(Ω*ω) from rfl]
    exact (starLim_add_le L (.add TLow Sq) Tail.2.1).trans_lt
      (max_lt (Mid.trans_lt (one_lt_of_eps E)) (Tail.2.2.2.2.trans_lt Tin))
  have LT := (thetaLim_lt_thetaLim_iff L bd wd).1 (bv.trans_lt (B.trans_eq (post_arg_theta n).symm))
  have bA : argD stdΩ b<postArg n := (le_self_add.trans (argD_add_argE b).le).trans_lt
    (LT.resolve_right (fun Q=>ws.not_ge (bv.symm.trans_le Q))).1
  have b0 : baseΩ b 0<oneInf stdΩ := by rw [baseΩ_zero,←infOp_one]; exact bI
  have lo : stdΩ 0≤baseΩ b 0 := by rw [stdΩ_zero,baseΩ_zero]; exact (one_lt_of_eps E).le
  obtain ⟨_,_,IT0⟩ := IT.total L M b0 lo (argD_mem_TRestr L bT)
  obtain ⟨_,q,r,ITq,QQ,_⟩ := IT.divideOmega L M b0 lo E IT0 (lvl_dvd 0 _)
  rw [baseΩ_zero] at QQ
  have qD : argD stdΩ b/Ω=q := by rw [QQ,Ordinal.mul_div_cancel _ Ω₁_pos.ne']
  let cap := Ω*ω+Ω
  have QU : q<cap+(n:O) := (mul_lt_mul_iff_right₀ Ω₁_pos).1 (by rw [←QQ]; exact bA)
  have dv : (ω:O)∣cap := dvd_add (dvd_mul_of_dvd_left omega_dvd_Omega _) omega_dvd_Omega
  obtain ⟨k,K⟩ := IT_Omega_mul_omega_add_Omega E (by rwa [←infOp_one])
  have ITtop := iotaT_eq L M b0 K
  have Lim : IsSuccLimit (diagonalExp b) :=
    cutExp_limit b (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos)
  have Target : iotaT stdΩ (baseΩ b) (limPart q) +
      ↑(chi (baseΩ b) (iotaT stdΩ (baseΩ b) (limPart q))) + q%ω < postExp b n := by
    rcases lt_or_ge q cap with Z|Z
    · obtain ⟨m,G⟩ := exists_lim_nat q
      have Lq := ITq.tsub L M b0
      rw [G] at Lq
      have Hq := restrPrefix L Lq
      have I := (iotaT_lt_iff L M b0 lo Hq (K.tsub L M b0)).2
        ((le_self_add.trans_eq (limPart_add_mod q)).trans_lt Z)
      rw [ITtop] at I
      have fin (x : O) (H : x<diagonalExp b) : ∀ m : ℕ,x+(m:O)<diagonalExp b := by
        intro n
        induction n with
        | zero => simpa only [Nat.cast_zero,add_zero] using H
        | succ n IH => rw [Nat.cast_succ,←add_assoc]; exact Lim.add_one_lt IH
      have U := fin _ I (chi (baseΩ b) (iotaT stdΩ (baseΩ b) (limPart q)))
      obtain ⟨v,V⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt q omega0_ne_zero)
      rw [V]
      exact (fin _ U v).trans_le (le_self_add.trans le_self_add)
    · obtain ⟨z,R⟩ := exists_add_of_le Z
      have Zn : z<(n:O) := (add_lt_add_iff_left cap).1 (R.symm.trans_lt QU)
      obtain ⟨m,MD⟩ := lt_omega0.1 (Zn.trans (natCast_lt_omega0 n))
      have J : q=cap+(m:O) := R.trans (congrArg (cap+·) MD)
      have MN : m<n := by exact_mod_cast (MD.symm.trans_lt Zn)
      obtain ⟨Lp,Mp⟩ := split_lim_nat m dv
      have C : chi (baseΩ b) (b*ω+b)=1 := by
        rw [chi_add M _ (one_lt_of_eps E).pos.ne']
        have J := chi_Omega0 (Ω:=baseΩ b)
        rw [baseΩ_zero] at J
        exact J
      rw [J,Lp,ITtop,C,Nat.cast_one,Mp,postExp]
      have F : (1:O)+(m:O)=(m:O)+1 := by exact_mod_cast Nat.one_add m
      rw [show b*ω+b=diagonalExp b from rfl,add_assoc,F,add_assoc]
      exact (add_lt_add_iff_left _).2 (by exact_mod_cast Nat.succ_lt_succ MN)
  rw [muBase,baseΩ_one,muOp,qD,postPower]
  exact (isNormal_opow one_lt_omega0).strictMono Target

theorem first_post_mode_arithmetic_location_or_mismatch {R : Rows}
    (hR : presents (·≤2) false R) {n : ℕ} (NP : 0<n) :
    ∃ a,IsLeast {b : O | b≤nativeChainIndex 1 ∧ IsEps b ∧ postPower b n≤muVal R b} a ∧
      a≤postLandmark n ∧ muVal R a=postPower a n ∧ lhVal a=postCrest R a n ∧
      (a=postLandmark n → muVal R a=muBase 1 a) ∧
      (a<postLandmark n → muBase 1 a<muVal R a) := by
  obtain ⟨a,L,H,M,W,E⟩ := first_native_post_mode_no_later_than_arithmetic hR NP
  exact ⟨a,L,H,M,W,E,fun A=>(repaired_post_cap_strictly_smaller_before_landmark L.1.2.1 A).trans_eq M.symm⟩

theorem positive_post_mode_cannot_occur_at_or_before_diagonal {R : Rows}
    (hR : presents (·≤2) false R) {a : O} {n : ℕ} (NP : 0<n)
    (AH : a≤nativeChainIndex 1) (E : IsEps a) (M : postPower a n≤muVal R a) :
    secOmegaSuccZero<a := by
  have I : diagonalPower a<postPower a n := (isNormal_opow one_lt_omega0).strictMono
    ((le_self_add : diagonalExp a≤diagonalExp a+(n:O)).trans_lt (lt_add_one _))
  have A : secOmegaSuccZero≤a := (DotWilkenBridgeWeakDiagonalSolved.actual_weak_order_through_first_diagonal hR).1.2
    ⟨AH,E,((diagonal_power_eq E).symm.trans_lt I).le.trans M⟩
  refine A.lt_of_ne fun J=>?_ 
  subst a
  have N : (0:O)<n := by exact_mod_cast NP
  have P : diagonalNext secOmegaSuccZero<postPower secOmegaSuccZero n :=
    (isNormal_opow one_lt_omega0).strictMono (by
      unfold postExp
      exact ((add_one_le_of_lt ((lt_add_of_pos_right (diagonalExp secOmegaSuccZero) N)))).trans_lt (lt_add_one _))
  exact (P.trans_le M).ne (DotWilkenBridgeDiagonalCapExact.first_diagonal_exact_mu_and_wall hR).2.1.symm

#print axioms repaired_post_cap_strictly_smaller_before_landmark
#print axioms first_post_mode_arithmetic_location_or_mismatch
#print axioms positive_post_mode_cannot_occur_at_or_before_diagonal
end
end LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalEarly
