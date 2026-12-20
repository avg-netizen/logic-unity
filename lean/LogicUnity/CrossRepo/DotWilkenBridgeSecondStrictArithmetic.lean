import LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictSolved
import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleArithmetic

namespace LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictArithmetic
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
noncomputable section
set_option maxHeartbeats 2600000

theorem secondPoint_V : secondPoint=V (ω ^ ·) [ω,1] 1 := by
  rw [show V (ω ^ ·) [ω,1] 1=veblenWith G 1 1 by
    simp [G,V,FiniteArityVeblen.sec_zero_len],veblenWith_one G_normal]
  rfl

theorem secondPoint_eps : IsEps secondPoint := (show G secondPoint=secondPoint from deriv_fp G_normal 1) ▸ G_eps secondPoint

theorem secondPoint_lt_smallVeblen : secondPoint<smallVeblenOrdinal := by
  have W := (omega_lt_epsilon point_eps).trans point_lt_smallVeblen
  rw [secondPoint_V]
  apply V_lt_svo
  · intro c h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact W
    · exact one_lt_omega0.trans W
  · exact one_lt_omega0.trans W

theorem second_arg_poly : arg+1=poly [ω,1] 1 := by
  rw [arg_poly]
  simp [poly_cons,poly_allzero,add_assoc]

theorem second_point_exact_theta : theta stdΩ 2 0 (arg+1)=secondPoint := by
  have wn : IsNormal (ω ^ · : O→O) := isNormal_opow one_lt_omega0
  have wp : (0:O)<(ω:O)^(0:O) := by simp
  let l₀ : List O := [ω,1]
  have polyA : arg+1=poly l₀ 1 := second_arg_poly
  have low : secondPoint≤theta stdΩ 2 0 (arg+1) := by
    rw [secondPoint_V,second_arg_poly]
    exact V_le_theta_poly coeff_lt_Omega one_lt_Ω₁
  have Ac : arg+1<Ω^ω := by rw [polyA]; exact poly_lt_opow_omega coeff_lt_Omega one_lt_Ω₁
  have Bc := secondPoint_lt_smallVeblen.trans svo_lt_Ω₁
  have b1 := (admissible_epsilon secondPoint_eps).1
  have bp := b1.pos
  have bω := omega_lt_epsilon secondPoint_eps
  have coeffB : ∀ c∈l₀,c<secondPoint := by
    intro c hc
    simp only [l₀,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact bω
    · exact b1
  have closedPow : ∀ r<secondPoint, (ω:O)^r<secondPoint := fun r hr=>
    ((wn.strictMono hr).trans_eq secondPoint_eps)
  have hull : ∀ {u : O}, C stdΩ 2 0 (arg+1) secondPoint u → PolyLt secondPoint u := by
    refine polyLt_of_hull bp Bc.le (principal_of_eps secondPoint_eps) closedPow ?_
    intro ξ ξA Ξ
    obtain ⟨l',y',ll,yy,rfl⟩ := Ξ (ξA.trans Ac)
    let m := max l'.length l₀.length
    let p := List.replicate (m-l'.length) 0++l'
    let q := List.replicate (m-l₀.length) 0++l₀
    have len : p.length=q.length := by simp only [p,q,List.length_append,List.length_replicate]; omega
    have PB : ∀ c∈p,c<secondPoint := by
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
    have qp : poly q 1=poly l₀ 1 := by
      exact poly_pad _ _ _
    have cmp : poly p y'<poly q 1 := by rw [pp,qp,←polyA]; exact ξA
    rcases (poly_lt_iff_lex len (fun c hc=>(PB c hc).trans Bc) QB (yy.trans Bc) one_lt_Ω₁).1 cmp with Lex|⟨Eq,J⟩
    · have T : secondPoint=V (ω ^ ·) q 1 := by rw [secondPoint_V]; exact congrFun (V_pad wn wp (m-l₀.length) l₀).symm 1
      have Vt : V (ω ^ ·) p (y'+1)<secondPoint := by
        rw [T]
        exact V_lt_of_lexLt wn wp len Lex (fun c hc=>T ▸ PB c hc)
          (T ▸ ((principal_of_eps secondPoint_eps) yy b1))
      have L := theta_poly_le_V_succ (fun c hc=>(PB c hc).trans Bc) (yy.trans Bc) (Vt.trans Bc)
      rw [pp] at L
      exact L.trans_lt Vt
    · have Y0 : y'=0 := Order.lt_one_iff.1 J
      have F : poly l' y'=arg := by rw [←pp,Eq,poly_pad,Y0,arg_poly]
      rw [F,point_exact_theta]
      exact secondPoint_above_first
  have H : ∀ z, C stdΩ 2 0 (arg+1) secondPoint z → z<Ω → z<secondPoint := by
    intro z Z zΩ
    have H : z<Ω^ω := zΩ.trans (by simpa only [opow_one] using
      (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
    obtain ⟨l,y,_,Y,rfl⟩ := hull Z H
    rw [poly_allzero (poly_lt_Ω₁_implies_allzero zΩ)]
    exact Y
  exact (theta_le_of_candidate (by decide) ⟨Bc,H,polyA ▸ poly_mem_C bp Bc.le coeffB b1⟩).antisymm
    low


theorem second_argument_in_domain : arg+1<thetaSup stdΩ 2 1 := by
  have Q : arg+1<Ω^Ω := by
    rw [second_arg_poly]
    exact (poly_lt_opow_omega coeff_lt_Omega one_lt_Ω₁).trans
      ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
  exact Q.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)

theorem second_point_argD : argD stdΩ secondPoint=arg := by
  have Dd := second_argument_in_domain.trans_le
    (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have S : thetaLim stdΩ 0 (arg+1)=secondPoint := by
    rw [thetaLim_eq stdLadder (by decide) second_argument_in_domain,second_point_exact_theta]
  rw [←S]
  exact theta0_argD stdLadder Dd (by rw [arg_step]; exact dvd_add (dvd_mul_right _ _) (dvd_refl _)) one_lt_Ω₁

theorem second_point_repaired_mu : muBase 1 secondPoint=secondPoint^ω*ω := by
  let L := stdLadder
  have E := secondPoint_eps
  let M := baseLadder (.inr E)
  have argD_eq := second_point_argD
  have form : arg=Ω*(Ω*ω+1) := by rw [arg_step,d,mul_add_one]
  have aI : secondPoint<oneInf stdΩ := secondPoint_lt_smallVeblen.trans svo_lt_oneInf
  have a1 := one_lt_of_eps E
  have P : ∃ n, IT stdΩ (baseΩ secondPoint) n (Ω*ω) (secondPoint*ω) := by
    refine ⟨1,?_⟩
    have x := IT.theta (n:=0) (k:=0) (Ω:=stdΩ) (Ωα:=baseΩ secondPoint)
      ((L.one_lt 0).trans ((L.lt_succ 1).trans (Omega_lt_thetaLimSup L 1)))
      (IT.par (by simpa only [baseΩ_zero] using a1))
    rw [thetaLim_one_general L,thetaLim_one_general M,baseΩ_zero] at x
    exact x
  obtain ⟨n,H⟩ := P
  have iota := iotaT_eq L M aI H
  have ch : chi (baseΩ secondPoint) (secondPoint*ω)=0 := by
    have aL : secondPoint+1<(baseΩ secondPoint) 1 := M.add_one_lt (by simpa only [baseΩ_zero] using M.lt_succ 0)
    have C : ω^(secondPoint+1)=secondPoint*ω := by rw [opow_add_one,E]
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
  change ω^(iotaT stdΩ (baseΩ secondPoint) (limPart (Ω*ω+1)) +
    ↑(chi (baseΩ secondPoint) (iotaT stdΩ (baseΩ secondPoint) (limPart (Ω*ω+1)))) + (Ω*ω+1)%ω)=_
  rw [lp,iota,ch,Nat.cast_zero,add_zero,md,opow_add_one,opow_mul,E]

theorem repaired_mu_le_cycle_of_coefficient_le {b : O} (E : IsEps b)
    (bi : b<oneInf stdΩ) (B : argD stdΩ b≤d) :
    muBase 1 b≤b^ω := by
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
  rcases B.lt_or_eq with D|D
  · obtain ⟨n,T⟩ := iota_d_shift E bi
    have lo : stdΩ 0≤baseΩ b 0 := by rw [stdΩ_zero,baseΩ_zero]; exact b1.le
    have tr : TRestr stdΩ (baseΩ b 0) (argD stdΩ b) := by
      simpa only [baseΩ_zero] using argD_mem_TRestr L H
    have J := (iotaT_lt_iff L M I lo tr (T.tsub L M I)).2 D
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
    exact ((isNormal_opow one_lt_omega0).strictMono J').le
  · obtain ⟨n,T⟩ := iota_omega_shift E
    have Y : argD stdΩ b/Ω=Ω*ω := by
      rw [D,d,Ordinal.mul_div_cancel _ (L.pos 1).ne']
    have dv : (ω:O)∣Ω*ω := by
      exact dvd_mul_of_dvd_left
        (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (L.principal 1)
          (L.pos 1).ne' omega0_lt_Ω₁.le) _
    have Z := Ordinal.mod_eq_zero_of_dvd dv
    have lp : limPart (Ω*ω)=Ω*ω := by simpa only [Z,add_zero] using limPart_add_mod (Ω*ω)
    rw [muBase,baseΩ_one,muOp,Y,lp,iotaT_eq L M I T,chi_mark_mul_omega E,Nat.cast_zero,add_zero,Z,add_zero,U]


theorem next_strict_repaired_is_second_point :
    IsLeast {a : O | point<a ∧ IsEps a ∧ a^ω<muBase 1 a} secondPoint := by
  refine ⟨⟨secondPoint_above_first,secondPoint_eps,?_⟩,?_⟩
  · rw [second_point_repaired_mu]
    simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0
      (opow_pos ω (one_lt_of_eps secondPoint_eps).pos)
  intro b ⟨PB,E,S⟩
  by_contra! BS
  have BW := BS.trans (secondPoint_lt_smallVeblen.trans svo_lt_oneInf)
  have BI : b < infOp 1 := by rwa [infOp_one]
  have B1 := one_lt_of_eps E
  have H : IsTheta0 stdΩ b := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) B1.le BI
  obtain ⟨bd,_,bv⟩ := H.spec stdLadder
  have Dd := second_argument_in_domain.trans_le
    (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have T : thetaLim stdΩ 0 (arg+1)=secondPoint := by
    rw [thetaLim_eq stdLadder (by decide) second_argument_in_domain,second_point_exact_theta]
  have C0 : UpperClosed stdΩ 0 (arg+1) := .sum arg_closed (.small le_rfl)
  have ST := UpperClosed.star_le stdLadder C0 (TLim_mono stdLadder (C0.tlimZero stdLadder) 1 (by decide))
  have K := (thetaLim_lt_thetaLim_iff stdLadder bd Dd).1 (bv.trans_lt (BS.trans_eq T.symm))
  have L := (K.resolve_right (fun X=>B1.not_ge (bv.symm.trans_le (X.trans ST)))).1
  have A0 : arg0 stdΩ b≤arg := Order.lt_add_one_iff.1 L
  have PD : argD stdΩ b<arg := by
    have U : argD stdΩ b≤arg := (le_self_add.trans (argD_add_argE b).le).trans A0
    refine U.lt_of_ne fun Eq=>?_
    have EE : arg0 stdΩ b=arg := A0.antisymm
      (Eq.symm.trans_le (le_self_add.trans (argD_add_argE b).le))
    apply PB.not_ge
    have R := bv
    rw [EE,thetaLim_eq stdLadder (by decide) arg_lt_sup,point_exact_theta] at R
    exact R.symm.le
  have AD : argD stdΩ b≤d := by
    let i := Ω*ω
    obtain ⟨k,K⟩ := (lvl_dvd 0 (arg0 stdΩ b) : Ω∣argD stdΩ b)
    by_contra! G
    have Q : i<k := (mul_lt_mul_iff_right₀ (stdLadder.pos 1)).1 (by
      change Ω*i<Ω*k
      rw [←K]; exact G)
    have R := mul_le_mul_right (Order.add_one_le_of_lt Q) Ω
    rw [mul_add_one,←K] at R
    exact (PD.trans_eq arg_step).not_ge R
  exact S.not_ge (repaired_mu_le_cycle_of_coefficient_le E BW AD)

#print axioms second_point_exact_theta
#print axioms second_point_repaired_mu
#print axioms next_strict_repaired_is_second_point
end
end LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictArithmetic
