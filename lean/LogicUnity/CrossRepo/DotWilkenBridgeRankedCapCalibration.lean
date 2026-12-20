import LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo
import LogicUnity.CrossRepo.DotWilkenBridgeRankedCapRealize
import LogicUnity.CrossRepo.WilkenBridgeGeneralRoomClimbing
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakExactSet
import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootSolved
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictArithmetic

namespace LogicUnity.CrossRepo.DotWilkenBridgeRankedCapCalibration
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
open DotWilkenHeight Wilken2021W22Witness
open private omega_lt_epsilon from LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerTheta
open private d arg_step arg_closed iota_omega_shift chi_mark_mul_omega from
  LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
open DotWilkenBridgeFiniteBranchWallsArithmetic
open DotWilkenBridgeUniformRestartArithmetic DotWilkenBridgeUniformRestartLimit
open DotWilkenBridgeUniformRestartComparison (branch_fixed_by_earlier)
open DotWilkenBridgeTransfiniteWeakExactSet
open DotWilkenBridgeLimitWeakSolved
open DotWilkenBridgeNextCycleArithmetic
open DotWilkenBridgeWeakCycleOrder
open private d_expr from LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeRankedCapRealize
open DotWilkenBridgeFiniteBranchWallsCap
open WilkenBridgeGeneralRoomClimbing (veblen_G_eta_second_tower)
open AnswerCoreFirstChainThreshold RnKappaRecursion RnCarlsonRow2Recurrence
noncomputable section
set_option maxHeartbeats 2500000

def principalPoint (η : O) : O := veblenWith G ((ω:O)^η) 0
def principalArg (η : O) : O := Ω*(Ω*ω+(ω:O)^η)

theorem principal_point_V (η : O) : principalPoint η=V (ω^·) [ω,(ω:O)^η] 0 := by
  simp [principalPoint,G,V,FiniteArityVeblen.sec_zero_len]

theorem principal_arg_poly (η : O) : principalArg η=poly [ω,(ω:O)^η] 0 := by
  simp [principalArg,poly_cons,poly_allzero,opow_one,mul_add,mul_assoc]

theorem principal_point_eps (η : O) : IsEps (principalPoint η) := by
  let a := principalPoint η
  have F : G a=a := by
    have W : a∈Set.range (veblenWith G ((ω:O)^η)) := ⟨0,rfl⟩
    have H := (mem_range_veblenWith G_normal (opow_ne_zero _ omega0_pos.ne')).1 W 0
      (opow_pos _ omega0_pos)
    simpa only [veblenWith_zero] using H
  change (ω:O)^a=a
  exact (congrArg ((ω:O)^·) F.symm).trans ((DotWilkenBridgeNativeSecondTower.G_eps a).trans F)

private theorem principal_coeff_lt_Omega {η : O} (B : (ω:O)^η < Ω) :
    ∀ c∈([ω,(ω:O)^η] : List O),c < Ω := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl)
  · exact omega0_lt_Ω₁
  · exact B

theorem principal_coefficient_exact_theta {η : O} (D : (ω:O)^η < principalPoint η)
    (B : principalPoint η < smallVeblenOrdinal) : theta stdΩ 2 0 (principalArg η)=(principalPoint η) := by
  have Co := principal_coeff_lt_Omega (D.trans (B.trans svo_lt_Ω₁))
  have wn : IsNormal (ω ^ · : O→O) := isNormal_opow one_lt_omega0
  have wp : (0:O)<(ω:O)^(0:O) := by simp
  let l₀ : List O := [ω,(ω:O)^η]
  have polyA : (principalArg η)=poly l₀ 0 := principal_arg_poly η
  have low : (principalPoint η) ≤ theta stdΩ 2 0 (principalArg η) := by
    rw [principal_point_V,principal_arg_poly η]
    exact V_le_theta_poly Co Ω₁_pos
  have Ac : (principalArg η) < Ω^ω := by rw [polyA]; exact poly_lt_opow_omega Co Ω₁_pos
  have Bc := B.trans svo_lt_Ω₁
  have b1 := (admissible_epsilon (principal_point_eps η)).1
  have bp := b1.pos
  have bω := omega_lt_epsilon (principal_point_eps η)
  have coeffB : ∀ c∈l₀,c < (principalPoint η) := by
    intro c hc
    simp only [l₀,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact bω
    · exact D
  have closedPow : ∀ r < (principalPoint η), (ω:O)^r < (principalPoint η) := fun r hr=>
    ((wn.strictMono hr).trans_eq (principal_point_eps η))
  have hull : ∀ {u : O}, C stdΩ 2 0 (principalArg η) (principalPoint η) u → PolyLt (principalPoint η) u := by
    refine polyLt_of_hull bp Bc.le (principal_of_eps (principal_point_eps η)) closedPow ?_
    intro ξ ξA Ξ
    obtain ⟨l',y',ll,yy,rfl⟩ := Ξ (ξA.trans Ac)
    let m := max l'.length l₀.length
    let p := List.replicate (m-l'.length) 0++l'
    let q := List.replicate (m-l₀.length) 0++l₀
    have len : p.length=q.length := by simp only [p,q,List.length_append,List.length_replicate]; omega
    have PB : ∀ c∈p,c < (principalPoint η) := by
      intro c hc
      rcases List.mem_append.1 hc with L|L
      · rw [List.eq_of_mem_replicate L]; exact bp
      · exact ll c L
    have QB : ∀ c∈q,c < Ω := by
      intro c hc
      rcases List.mem_append.1 hc with L|L
      · rw [List.eq_of_mem_replicate L]; exact Ω₁_pos
      · exact Co c L
    have pp : poly p y'=poly l' y' := by
      exact poly_pad _ _ _
    have qp : poly q 0=poly l₀ 0 := by
      exact poly_pad _ _ _
    have cmp : poly p y'<poly q 0 := by rw [pp,qp,←polyA]; exact ξA
    have Lex : LexLt p q := by
      rcases (poly_lt_iff_lex len (fun c hc=>(PB c hc).trans Bc) QB (yy.trans Bc) Ω₁_pos).1 cmp with H|⟨_,J⟩
      · exact H
      · exact (not_lt_bot J).elim
    have T : (principalPoint η)=V (ω ^ ·) q 0 := by rw [principal_point_V]; exact congrFun (V_pad wn wp (m-l₀.length) l₀).symm 0
    have Vt : V (ω ^ ·) p (y'+1) < (principalPoint η) := by
      rw [T]
      exact V_lt_of_lexLt wn wp len Lex (fun c hc=>T ▸ PB c hc)
        (T ▸ ((principal_of_eps (principal_point_eps η)) yy b1))
    have L := theta_poly_le_V_succ (fun c hc=>(PB c hc).trans Bc) (yy.trans Bc) (Vt.trans Bc)
    rw [pp] at L
    exact L.trans_lt Vt
  have H : ∀ z, C stdΩ 2 0 (principalArg η) (principalPoint η) z → z < Ω → z < (principalPoint η) := by
    intro z Z zΩ
    have H : z < Ω^ω := zΩ.trans (by simpa only [opow_one] using
      (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
    obtain ⟨l,y,_,Y,rfl⟩ := hull Z H
    rw [poly_allzero (poly_lt_Ω₁_implies_allzero zΩ)]
    exact Y
  exact (theta_le_of_candidate (by decide) ⟨Bc,H,polyA ▸ poly_mem_C bp Bc.le coeffB bp⟩).antisymm
    low

theorem principal_argument_in_domain {η : O} (B : (ω:O)^η < Ω) :
    principalArg η < thetaSup stdΩ 2 1 := by
  rw [principal_arg_poly]
  have T := (poly_lt_opow_omega (principal_coeff_lt_Omega B) Ω₁_pos).trans
    ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
  exact T.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)

theorem principal_argument_data {η : O} (D : (ω:O)^η < principalPoint η)
    (B : principalPoint η < smallVeblenOrdinal) :
    thetaLim stdΩ 0 (principalArg η)=principalPoint η ∧
      argD stdΩ (principalPoint η)=principalArg η ∧ argE stdΩ (principalPoint η)=0 := by
  have X := principal_argument_in_domain (D.trans (B.trans svo_lt_Ω₁))
  have Dd : principalArg η<thetaLimSup stdΩ 1 := X.trans_le
    (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have T : thetaLim stdΩ 0 (principalArg η)=principalPoint η := by
    rw [thetaLim_eq stdLadder (by decide) X,principal_coefficient_exact_theta D B]
  have Div : Ω∣principalArg η := dvd_mul_right _ _
  refine ⟨T,?_,?_⟩
  · rw [←T]
    simpa only [add_zero] using (theta0_argD stdLadder (s:=0) (d:=principalArg η)
      (by simpa only [add_zero] using Dd) Div Ω₁_pos)
  · rw [←T,argE,arg0_thetaLim stdLadder Dd,Ordinal.mod_eq_zero_of_dvd Div]

theorem repaired_mu_of_principal_argument {a η : O} (E : IsEps a) (P : 0 < η)
    (D : (ω:O)^η < a) (WA : a < oneInf stdΩ) (A : argD stdΩ a=principalArg η) :
    muBase 1 a=rankedIndex a η := by
  let L := stdLadder
  let M := baseLadder (.inr E)
  have L0 : baseΩ a 0 < oneInf stdΩ := by rwa [baseΩ_zero]
  obtain ⟨n,J⟩ := iota_omega_shift E
  have T : IT stdΩ (baseΩ a) 0 ((ω:O)^η) ((ω:O)^η) := IT.par (by simpa only [baseΩ_zero] using D)
  obtain ⟨k,K⟩ := IT.add_dom L M L0 ((ω:O)^η) J T
  have I := iotaT_eq L M L0 K
  have dv : (ω:O)∣Ω*ω+(ω:O)^η := dvd_add (dvd_mul_of_dvd_left
    (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (L.principal 1)
      (L.pos 1).ne' omega0_lt_Ω₁.le) _) (by
        rw [←opow_one (ω:O)]
        simpa only [opow_one] using opow_dvd_opow (ω:O) (one_le_iff_pos.2 P))
  have Mod := Ordinal.mod_eq_zero_of_dvd dv
  have LP : limPart (Ω*ω+(ω:O)^η)=Ω*ω+(ω:O)^η := by simpa only [Mod,add_zero] using
    (limPart_add_mod (Ω*ω+(ω:O)^η))
  have C : chi (baseΩ a) (a*ω+(ω:O)^η)=0 := by
    rw [chi_add M _ (opow_ne_zero _ omega0_pos.ne')]
    exact chi_of_lt (by simpa only [baseΩ_zero] using D)
  have Eq : argD stdΩ a/Ω=Ω*ω+(ω:O)^η := by
    rw [A,principalArg,Ordinal.mul_div_cancel _ (L.pos 1).ne']
  rw [muBase,baseΩ_one,muOp,Eq,LP,I,C,Nat.cast_zero,add_zero,Mod,add_zero,rankedIndex,cutExp]

theorem repaired_mu_at_principal_point {η : O} (P : 0 < η)
    (D : (ω:O)^η < principalPoint η) (B : principalPoint η < smallVeblenOrdinal) :
    muBase 1 (principalPoint η)=rankedIndex (principalPoint η) η :=
  repaired_mu_of_principal_argument (principal_point_eps η) P D (B.trans svo_lt_oneInf)
    (principal_argument_data D B).2.1

open private restrPrefix from LogicUnity.CrossRepo.Wilken2021MuNormal
open private lowPower from LogicUnity.CrossRepo.Wilken2021MuProbe
open private starLim_zero_thetaLim_one_le_starLim from LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo

theorem below_principal_point_repaired_strictly_under_ranked_cap {η b : O}
    (P : 0 < η) (E : IsEps b) (Eb : η < b) (S : b < principalPoint η)
    (D : (ω:O)^η < principalPoint η) (B : principalPoint η < smallVeblenOrdinal) :
    muBase 1 b < rankedIndex b η := by
  let w := principalPoint η
  let L := stdLadder
  let M := baseLadder (.inr E)
  have wI : w < infOp 1 := by rw [infOp_one]; exact B.trans svo_lt_oneInf
  have bI := S.trans wI
  have wT : IsTheta0 stdΩ w := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O))
      (epsP₁₉ (principal_point_eps η)) (one_lt_of_eps (principal_point_eps η)).le wI
  have bT : IsTheta0 stdΩ b := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) (one_lt_of_eps E).le bI
  obtain ⟨bd,_,bv⟩ := bT.spec L
  have wA := principal_argument_data D B
  have wd := (principal_argument_in_domain (D.trans (B.trans svo_lt_Ω₁))).trans_le
    (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have ηΩ : η<Ω := (Eb.trans S).trans (B.trans svo_lt_Ω₁)
  have tail : thetaLim stdΩ 1 η=Ω*(ω:O)^η := by
    rw [lowPower L (mu_eps_succ L 0) (ηΩ.trans_le
      (by rw [←mul_one Ω]; exact mul_le_mul_right one_lt_omega0.le _)),opow_add,mu_eps_succ L 0]
  have Y2 := ηΩ.trans (L.lt_succ 1)
  have Y3 := Y2.trans (L.lt_succ 2)
  have YDom := Y2.trans (Omega_lt_thetaLimSup L 1)
  have Tc : TLim stdΩ 1 η := .lowΩ ηΩ
  have THigh : TLim stdΩ 1 (thetaLim stdΩ 1 η) := .high le_rfl Y3 Tc
  have starHi : starLim stdΩ 0 (thetaLim stdΩ 1 η)≤η :=
    (starLim_zero_thetaLim_one_le_starLim L Tc YDom Y3).trans (starLim_le_self L (.lowΩ ηΩ) ηΩ)
  have DC : UpperClosed stdΩ 0 d := by
    rw [←d_expr]
    exact .theta (by decide)
      ((stdLadder.add_one_lt (stdLadder.lt_succ 1)).trans (Omega_lt_thetaLimSup stdLadder 1))
      (.sum (UpperClosed.omega stdLadder (m:=0) (k:=1) (by decide)) (.small le_rfl))
  have TLow : TLim stdΩ 1 d := TLim_mono L (DC.tlimZero L) 1 (by decide)
  have starLo : starLim stdΩ 0 d≤1 :=
    UpperClosed.star_le L DC TLow
  have ws : starLim stdΩ 0 (principalArg η)<b := by
    rw [principalArg,mul_add,←show d=Ω*(Ω*ω) from rfl,←tail]
    exact (starLim_add_le L TLow THigh).trans_lt
      (max_lt (starLo.trans_lt (one_lt_of_eps E)) (starHi.trans_lt Eb))
  have LT := (thetaLim_lt_thetaLim_iff L bd wd).1 (bv.trans_lt (S.trans_eq wA.1.symm))
  have bA : argD stdΩ b < principalArg η := (le_self_add.trans
    (argD_add_argE b).le).trans_lt (LT.resolve_right (fun Q=>ws.not_ge (bv.symm.trans_le Q))).1
  have b0 : baseΩ b 0 < oneInf stdΩ := by
    rw [baseΩ_zero,←infOp_one]
    exact bI
  have lo : stdΩ 0 ≤ baseΩ b 0 := by rw [stdΩ_zero,baseΩ_zero]; exact (one_lt_of_eps E).le
  obtain ⟨_,_,IT0⟩ := IT.total L M b0 lo (argD_mem_TRestr L bT)
  obtain ⟨_,q,r,ITq,QQ,_⟩ := IT.divideOmega L M b0 lo E IT0 (lvl_dvd 0 _)
  rw [baseΩ_zero] at QQ
  have qD : argD stdΩ b/Ω=q := by rw [QQ,Ordinal.mul_div_cancel _ Ω₁_pos.ne']
  have QU : q < Ω*ω+(ω:O)^η := (mul_lt_mul_iff_right₀ Ω₁_pos).1 (by rw [←QQ]; exact bA)
  have bδ : (ω:O)^η < b := ((isNormal_opow one_lt_omega0).strictMono Eb).trans_eq E
  have P0 : IT stdΩ (baseΩ b) 0 ((ω:O)^η) ((ω:O)^η) :=
    IT.par (by simpa only [baseΩ_zero] using bδ)
  obtain ⟨n,J⟩ := iota_omega_shift E
  obtain ⟨k,K⟩ := IT.add_dom L M b0 ((ω:O)^η) J P0
  obtain ⟨m,G⟩ := exists_lim_nat q
  have Lq := ITq.tsub L M b0
  rw [G] at Lq
  have Hq := restrPrefix L Lq
  have LQ : limPart q < Ω*ω+(ω:O)^η := (le_self_add.trans_eq (limPart_add_mod q)).trans_lt QU
  have I := (iotaT_lt_iff L M b0 lo Hq (K.tsub L M b0)).2 LQ
  rw [iotaT_eq L M b0 K] at I
  have Lim : IsSuccLimit (b*ω+(ω:O)^η) :=
    isSuccLimit_add _ (RnCarlsonRecurrence.isSuccLimit_omega0_opow P)
  have AddFinite (x : O) (H : x < b*ω+(ω:O)^η) :
      ∀ m : ℕ,x+(m:O) < b*ω+(ω:O)^η := by
    intro m
    induction m with
    | zero => simpa only [Nat.cast_zero,add_zero] using H
    | succ m IH => rw [Nat.cast_succ,←add_assoc]; exact Lim.add_one_lt IH
  have U := AddFinite _ I (chi (baseΩ b) (iotaT stdΩ (baseΩ b) (limPart q)))
  obtain ⟨v,V⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt q omega0_pos.ne')
  have UU := AddFinite _ U v
  rw [muBase,baseΩ_one,muOp,qD,rankedIndex,cutExp,V]
  exact (isNormal_opow one_lt_omega0).strictMono UU

theorem principal_marker_first_host_comparison {R : Rows} (hR : presents (·≤2) false R)
    {η : O} (P : 0 < η) (D : (ω:O)^η < principalPoint η)
    (B : principalPoint η < smallVeblenOrdinal) :
    let w := principalPoint η
    ∃ a, IsLeast {b : O | η < b ∧ b ≤ nativeChainIndex 1 ∧ IsEps b ∧ rankedIndex b η ≤ muVal R b} a ∧
      a ≤ w ∧ muVal R a=rankedIndex a η ∧ lhVal a=rankedCrest R a η ∧
      (a=w → muVal R a=muBase 1 a) ∧ (a < w → muBase 1 a < muVal R a) := by
  let w := principalPoint η
  have wH : w < nativeChainIndex 1 := by
    rw [HeightChainUpper.host,towerID_eq_thetaSup]
    exact B.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)
  have E := principal_point_eps η
  have X := veblen_G_eta_second_tower hR ((ω:O)^η) 0 D wH.le
  have Q : rankedIndex w η ≤ muVal R w := by
    change w^ω*(ω:O)^((ω:O)^η) ≤ muVal R w at X
    rw [rankedIndex,cutExp,opow_add,opow_mul,E]
    exact X
  have Et : η < w := (Ordinal.right_le_opow η one_lt_omega0).trans_lt D
  let C := {b : O | η < b ∧ b ≤ nativeChainIndex 1 ∧ IsEps b ∧ rankedIndex b η ≤ muVal R b}
  have CW : w∈C := ⟨Et,wH.le,E,Q⟩
  let a := sInf C
  have L : IsLeast C a := isLeast_csInf ⟨w,CW⟩
  obtain ⟨M,V⟩ := first_ranked_principal_host_exact hR P L
  refine ⟨a,L,L.2 CW,M,V,?_,?_⟩
  · intro Eq
    rw [Eq] at M ⊢
    exact M.trans (repaired_mu_at_principal_point P D B).symm
  · intro S
    rw [M]
    exact below_principal_point_repaired_strictly_under_ranked_cap P L.1.2.2.1 L.1.1 S D B

#print axioms below_principal_point_repaired_strictly_under_ranked_cap
#print axioms principal_marker_first_host_comparison
#print axioms principal_coefficient_exact_theta
#print axioms repaired_mu_at_principal_point
end
end LogicUnity.CrossRepo.DotWilkenBridgeRankedCapCalibration
