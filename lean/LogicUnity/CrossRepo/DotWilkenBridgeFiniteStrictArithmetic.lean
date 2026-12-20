import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictNative
import LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictSolved
import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleArithmetic

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictArithmetic
open Ordinal Order Wilken2021 OriginalProblems.Patterns
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightThetaSvo hiding O
open FiniteArityVeblen (Sec V LexLt V_pad base_fixes V_lt_svo)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open RnTernaryVeblen
open DotWilkenBridgeSecondTowerTheta (Ω point point_eps arg arg_poly point_exact_theta point_lt_smallVeblen)
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps)
open DotWilkenBridgeSecondStrictSolved
open DotWilkenBridgeFirstRestartUpper
open Wilken2021W22Witness
open private omega_lt_epsilon coeff_lt_Omega from LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerTheta
open private d arg_step arg_lt_sup arg_closed iota_d_shift iota_omega_shift chi_mark_mul_omega from
  LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
open DotWilkenBridgeSecondStrictArithmetic DotWilkenBridgeFiniteStrictNative
open DotWilkenHeight
noncomputable section
set_option maxHeartbeats 2600000

theorem finiteStrict_V (n : Nat) : finiteStrict n=V (ω ^ ·) [ω,1] (n:O) := by
  rw [show V (ω ^ ·) [ω,1] (n:O)=veblenWith G 1 (n:O) by
    simp [G,V,FiniteArityVeblen.sec_zero_len],veblenWith_one G_normal]
  rfl

theorem finiteStrict_lt_smallVeblen (n : Nat) : finiteStrict n < smallVeblenOrdinal := by
  have W := (omega_lt_epsilon point_eps).trans point_lt_smallVeblen
  rw [finiteStrict_V]
  apply V_lt_svo
  · intro c h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact W
    · exact one_lt_omega0.trans W
  · exact (natCast_lt_omega0 n).trans W


theorem finiteStrict_lt_BHO (n : Nat) : finiteStrict n < towerID 1 := by
  rw [towerID_eq_thetaSup]
  exact (finiteStrict_lt_smallVeblen n).trans
    (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)

theorem finite_strict_arg_poly (n : Nat) : arg+(n:O)=poly [ω,1] (n:O) := by
  rw [arg_poly]
  simp [poly_cons,poly_allzero,add_assoc]

theorem finite_strict_exact_theta (n : Nat) :
    theta stdΩ 2 0 (arg+(n:O))=finiteStrict n := by
  induction n using Nat.strong_induction_on with
  | h n IH =>
    have wn : IsNormal (ω ^ · : O→O) := isNormal_opow one_lt_omega0
    have wp : (0:O)<(ω:O)^(0:O) := by simp
    let l₀ : List O := [ω,1]
    have polyA : arg+(n:O)=poly l₀ (n:O) := finite_strict_arg_poly n
    have low : (finiteStrict n)≤theta stdΩ 2 0 (arg+(n:O)) := by
      rw [(finiteStrict_V n),finite_strict_arg_poly]
      exact V_le_theta_poly coeff_lt_Omega ((natCast_lt_omega0 n).trans omega0_lt_Ω₁)
    have Ac : arg+(n:O)<Ω^ω := by rw [polyA]; exact poly_lt_opow_omega coeff_lt_Omega ((natCast_lt_omega0 n).trans omega0_lt_Ω₁)
    have Bc := (finiteStrict_lt_smallVeblen n).trans svo_lt_Ω₁
    have b1 := (admissible_epsilon (finiteStrict_eps n)).1
    have bp := b1.pos
    have bω := omega_lt_epsilon (finiteStrict_eps n)
    have coeffB : ∀ c∈l₀,c<(finiteStrict n) := by
      intro c hc
      simp only [l₀,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl
      · exact bω
      · exact b1
    have closedPow : ∀ r<(finiteStrict n), (ω:O)^r<(finiteStrict n) := fun r hr=>
      ((wn.strictMono hr).trans_eq (finiteStrict_eps n))
    have hull : ∀ {u : O}, C stdΩ 2 0 (arg+(n:O)) (finiteStrict n) u → PolyLt (finiteStrict n) u := by
      refine polyLt_of_hull bp Bc.le (principal_of_eps (finiteStrict_eps n)) closedPow ?_
      intro ξ ξA Ξ
      obtain ⟨l',y',ll,yy,rfl⟩ := Ξ (ξA.trans Ac)
      let m := max l'.length l₀.length
      let p := List.replicate (m-l'.length) 0++l'
      let q := List.replicate (m-l₀.length) 0++l₀
      have len : p.length=q.length := by simp only [p,q,List.length_append,List.length_replicate]; omega
      have PB : ∀ c∈p,c<(finiteStrict n) := by
        intro c hc
        rcases List.mem_append.1 hc with L|L
        · rw [List.eq_of_mem_replicate L]; exact bp
        · exact ll c L
      have QB : ∀ c∈q,c<Ω := by
        intro c hc
        rcases List.mem_append.1 hc with L|L
        · rw [List.eq_of_mem_replicate L]; exact Ω₁_pos
        · exact coeff_lt_Omega c L
      have pp : poly p y'=poly l' y' := by
        exact poly_pad _ _ _
      have qp : poly q (n:O)=poly l₀ (n:O) := by
        exact poly_pad _ _ _
      have cmp : poly p y'<poly q (n:O) := by rw [pp,qp,←polyA]; exact ξA
      rcases (poly_lt_iff_lex len (fun c hc=>(PB c hc).trans Bc) QB (yy.trans Bc) ((natCast_lt_omega0 n).trans omega0_lt_Ω₁)).1 cmp with Lex|⟨Eq,J⟩
      · have T : (finiteStrict n)=V (ω ^ ·) q (n:O) := by rw [(finiteStrict_V n)]; exact congrFun (V_pad wn wp (m-l₀.length) l₀).symm (n:O)
        have Vt : V (ω ^ ·) p (y'+1)<(finiteStrict n) := by
          rw [T]
          exact V_lt_of_lexLt wn wp len Lex (fun c hc=>T ▸ PB c hc)
            (T ▸ ((principal_of_eps (finiteStrict_eps n)) yy b1))
        have L := theta_poly_le_V_succ (fun c hc=>(PB c hc).trans Bc) (yy.trans Bc) (Vt.trans Bc)
        rw [pp] at L
        exact L.trans_lt Vt
      · obtain ⟨k,K⟩ := Ordinal.lt_omega0.1 (J.trans (natCast_lt_omega0 n))
        have KL : k < n := by exact_mod_cast (K.symm.trans_lt J)
        have F : poly l' y'=arg+(k:O) := by rw [←pp,Eq,poly_pad,K,finite_strict_arg_poly]
        rw [F,IH k KL]
        exact finiteStrict_strictMono KL
    have H : ∀ z, C stdΩ 2 0 (arg+(n:O)) (finiteStrict n) z → z<Ω → z<(finiteStrict n) := by
      intro z Z zΩ
      have H : z<Ω^ω := zΩ.trans (by simpa only [opow_one] using
        (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
      obtain ⟨l,y,_,Y,rfl⟩ := hull Z H
      rw [poly_allzero (poly_lt_Ω₁_implies_allzero zΩ)]
      exact Y
    exact (theta_le_of_candidate (by decide) ⟨Bc,H,polyA ▸ poly_mem_C bp Bc.le coeffB ((natCast_lt_omega0 n).trans bω)⟩).antisymm
      low



theorem finite_strict_argument_in_domain (n : Nat) : arg+(n:O)<thetaSup stdΩ 2 1 := by
  have Q : arg+(n:O)<Ω^Ω := by
    rw [finite_strict_arg_poly]
    exact (poly_lt_opow_omega coeff_lt_Omega ((natCast_lt_omega0 n).trans omega0_lt_Ω₁)).trans
      ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
  exact Q.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)

theorem finite_strict_argD (n : Nat) : argD stdΩ (finiteStrict n)=arg := by
  have Dd := (finite_strict_argument_in_domain n).trans_le
    (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have S : thetaLim stdΩ 0 (arg+(n:O))=(finiteStrict n) := by
    rw [thetaLim_eq stdLadder (by decide) (finite_strict_argument_in_domain n),finite_strict_exact_theta]
  rw [←S]
  exact theta0_argD stdLadder Dd (by rw [arg_step]; exact dvd_add (dvd_mul_right _ _) (dvd_refl _)) ((natCast_lt_omega0 n).trans omega0_lt_Ω₁)

theorem finite_strict_repaired_mu (n : Nat) : muBase 1 (finiteStrict n)=(finiteStrict n)^ω*ω := by
  let L := stdLadder
  have E := finiteStrict_eps n
  let M := baseLadder (.inr E)
  have argD_eq := finite_strict_argD n
  have form : arg=Ω*(Ω*ω+1) := by rw [arg_step,d,mul_add_one]
  have aI : (finiteStrict n)<oneInf stdΩ := (finiteStrict_lt_smallVeblen n).trans svo_lt_oneInf
  have a1 := one_lt_of_eps E
  have P : ∃ k, IT stdΩ (baseΩ (finiteStrict n)) k (Ω*ω) ((finiteStrict n)*ω) := by
    refine ⟨1,?_⟩
    have x := IT.theta (n:=0) (k:=0) (Ω:=stdΩ) (Ωα:=baseΩ (finiteStrict n))
      ((L.one_lt 0).trans ((L.lt_succ 1).trans (Omega_lt_thetaLimSup L 1)))
      (IT.par (by simpa only [baseΩ_zero] using a1))
    rw [thetaLim_one_general L,thetaLim_one_general M,baseΩ_zero] at x
    exact x
  obtain ⟨k,H⟩ := P
  have iota := iotaT_eq L M aI H
  have ch : chi (baseΩ (finiteStrict n)) ((finiteStrict n)*ω)=0 := by
    have aL : (finiteStrict n)+1<(baseΩ (finiteStrict n)) 1 := M.add_one_lt (by simpa only [baseΩ_zero] using M.lt_succ 0)
    have C : ω^((finiteStrict n)+1)=(finiteStrict n)*ω := by rw [opow_add_one,E]
    rw [←C,chi_opow M E aL,chi_add M _ one_ne_zero]
    exact chi_of_lt (by simpa only [baseΩ_zero] using a1)
  have div : arg/Ω=Ω*ω+1 := by rw [form,Ordinal.mul_div_cancel _ (L.pos 1).ne']
  have DV : (ω:O)∣Ω*ω := by
    exact dvd_mul_of_dvd_left
      (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (L.principal 1)
        (L.pos 1).ne' omega0_lt_Ω₁.le) _
  have md : (Ω*ω+1)%ω=1 := by
    obtain ⟨q,Q⟩ := DV
    rw [Q,Ordinal.mul_add_mod_self,Ordinal.mod_eq_of_lt one_lt_omega0]
  have lp : limPart (Ω*ω+1)=Ω*ω := by
    have Q := limPart_add_mod (Ω*ω+1)
    rw [md,←Order.succ_eq_add_one,←Order.succ_eq_add_one] at Q
    exact Order.succ_injective Q
  unfold muBase
  rw [baseΩ_one,muOp,argD_eq,div]
  change ω^(iotaT stdΩ (baseΩ (finiteStrict n)) (limPart (Ω*ω+1)) +
    ↑(chi (baseΩ (finiteStrict n)) (iotaT stdΩ (baseΩ (finiteStrict n)) (limPart (Ω*ω+1)))) + (Ω*ω+1)%ω)=_
  rw [lp,iota,ch,Nat.cast_zero,add_zero,md,opow_add_one,opow_mul,E]


theorem finite_strict_theta_and_argE (n : Nat) :
    thetaLim stdΩ 0 (arg+(n:O))=finiteStrict n ∧ argE stdΩ (finiteStrict n)=(n:O) := by
  have D := (finite_strict_argument_in_domain n).trans_le
    (Ordinal.le_iSup (fun m=>thetaSup stdΩ (m+2) 1) 0)
  have S : thetaLim stdΩ 0 (arg+(n:O))=finiteStrict n := by
    rw [thetaLim_eq stdLadder (by decide) (finite_strict_argument_in_domain n),finite_strict_exact_theta]
  refine ⟨S,?_⟩
  rw [←S,argE,arg0_thetaLim stdLadder D]
  exact (lvl_split0 stdLadder (by rw [arg_step]; exact dvd_add (dvd_mul_right _ _) (dvd_refl _))
    ((natCast_lt_omega0 n).trans omega0_lt_Ω₁)).2

theorem repaired_consecutive_finite_strict (n : Nat) :
    IsLeast {a : O | finiteStrict n < a ∧ IsEps a ∧ a^ω < muBase 1 a} (finiteStrict (n+1)) := by
  refine ⟨⟨finiteStrict_strictMono (Nat.lt_succ_self n),finiteStrict_eps _,?_⟩,?_⟩
  · rw [finite_strict_repaired_mu]
    simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0
      (opow_pos ω (one_lt_of_eps (finiteStrict_eps (n+1))).pos)
  intro b ⟨LB,E,S⟩
  by_contra! BS
  have BW := BS.trans ((finiteStrict_lt_smallVeblen (n+1)).trans svo_lt_oneInf)
  have BI : b < infOp 1 := by rwa [infOp_one]
  have B1 := one_lt_of_eps E
  have H : IsTheta0 stdΩ b := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) B1.le BI
  obtain ⟨bd,_,bv⟩ := H.spec stdLadder
  have Dd := (finite_strict_argument_in_domain (n+1)).trans_le
    (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have T := (finite_strict_theta_and_argE (n+1)).1
  have NatClosed (n : Nat) : UpperClosed stdΩ 0 (n:O) := by
    induction n with
    | zero => exact .small (by simp)
    | succ k IH => rw [Nat.cast_succ]; exact .sum IH (.small le_rfl)
  have C0 : UpperClosed stdΩ 0 (arg+((n+1:Nat):O)) := .sum arg_closed (NatClosed _)
  have ST := UpperClosed.star_le stdLadder C0 (TLim_mono stdLadder (C0.tlimZero stdLadder) 1 (by decide))
  have K := (thetaLim_lt_thetaLim_iff stdLadder bd Dd).1 (bv.trans_lt (BS.trans_eq T.symm))
  have L := (K.resolve_right (fun X=>B1.not_ge (bv.symm.trans_le (X.trans ST)))).1
  have AX : arg0 stdΩ b < arg+Ω := L.trans ((add_lt_add_iff_left arg).2
    ((natCast_lt_omega0 (n+1)).trans omega0_lt_Ω₁))
  have AQ : argD stdΩ b≤arg := by
    rcases (lvl_dvd 0 (arg0 stdΩ b) : Ω∣argD stdΩ b) with ⟨k,K⟩
    let i := Ω*ω+1
    have A : arg=Ω*i := by rw [arg_step,d,mul_add_one]
    by_contra! G
    have Q : i < k := (mul_lt_mul_iff_right₀ (stdLadder.pos 1)).1 (by rw [←A,←K]; exact G)
    have R := mul_le_mul_right (add_one_le_of_lt Q) Ω
    rw [mul_add_one,←A,←K] at R
    exact AX.not_ge (R.trans (le_self_add.trans (argD_add_argE b).le))
  have PD : argD stdΩ b < arg := AQ.lt_of_ne fun Eq=>by
    have X : argE stdΩ b < ((n+1:Nat):O) := (add_lt_add_iff_left arg).1
      ((Eq.symm ▸ (argD_add_argE b).le : arg+argE stdΩ b≤arg0 stdΩ b).trans_lt L)
    obtain ⟨k,U⟩ := Ordinal.lt_omega0.1 (X.trans (natCast_lt_omega0 _))
    have KL : k < n+1 := by exact_mod_cast (U.symm.trans_lt X)
    have E0 : arg0 stdΩ b=arg+(k:O) := by rw [←argD_add_argE,Eq,U]
    have R := bv
    rw [E0,(finite_strict_theta_and_argE k).1] at R
    exact LB.not_ge (R.symm.trans_le (finiteStrict_strictMono.monotone (Nat.lt_succ_iff.1 KL)))
  have AD : argD stdΩ b≤d := by
    let i := Ω*ω
    obtain ⟨k,K⟩ := (lvl_dvd 0 (arg0 stdΩ b) : Ω∣argD stdΩ b)
    by_contra! G
    have Q : i < k := (mul_lt_mul_iff_right₀ (stdLadder.pos 1)).1 (by
      change Ω*i<Ω*k
      rw [←K]; exact G)
    have R := mul_le_mul_right (add_one_le_of_lt Q) Ω
    rw [mul_add_one,←K] at R
    exact (PD.trans_eq arg_step).not_ge R
  exact S.not_ge (repaired_mu_le_cycle_of_coefficient_le E BW AD)

#print axioms finite_strict_exact_theta
#print axioms finite_strict_repaired_mu
#print axioms repaired_consecutive_finite_strict
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictArithmetic
