import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootSolved
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictArithmetic

namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootArithmetic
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
noncomputable section
set_option maxHeartbeats 2500000

theorem veblenWith_two_is_second_derivative :
    veblenWith G 2=deriv (deriv G) := by
  have GN := isNormal_veblenWith G_normal 2
  have DN := isNormal_deriv G
  have X : Set.range (veblenWith G 2)=Set.range (deriv (deriv G)) := by
    ext a
    rw [mem_range_veblenWith G_normal (two_ne_zero),mem_range_deriv DN]
    constructor
    · intro T
      simpa only [veblenWith_one G_normal] using T 1 one_lt_two
    · intro D b B
      have A : G a=a := (mem_range_deriv G_normal).1 ⟨a,D⟩
      have L : b≤1 := Order.lt_add_one_iff.1 (by simpa only [one_add_one_eq_two] using B)
      rcases L.lt_or_eq with L|rfl
      · obtain rfl := Order.lt_one_iff.1 L
        rw [veblenWith_zero,A]
      · rwa [veblenWith_one G_normal]
  exact ((enumOrd_range GN.strictMono).symm.trans (congrArg enumOrd X)).trans
    (enumOrd_range (isNormal_deriv (deriv G)).strictMono)

theorem second_coefficient_V : secondCoefficientPoint=V (ω^·) [ω,2] 0 := by
  rw [show V (ω^·) [ω,2] 0=veblenWith G 2 0 by simp [G,V,FiniteArityVeblen.sec_zero_len],
    veblenWith_two_is_second_derivative]
  rfl

theorem second_coefficient_eps : IsEps secondCoefficientPoint := by
  rw [second_coefficient_V]
  exact base_fixes (isNormal_opow one_lt_omega0) (by simp) omega0_pos _ 0

private theorem coeff2_lt_Omega : ∀ c∈([ω,2] : List O),c<Ω := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro c (rfl|rfl)
  · exact omega0_lt_Ω₁
  · exact (show (2:O)<ω from by exact_mod_cast natCast_lt_omega0 2).trans omega0_lt_Ω₁

theorem second_coefficient_lt_svo : secondCoefficientPoint<smallVeblenOrdinal := by
  have W := (omega_lt_epsilon point_eps).trans point_lt_smallVeblen
  rw [second_coefficient_V]
  apply V_lt_svo
  · intro c C
    simp only [List.mem_cons,List.not_mem_nil,or_false] at C
    rcases C with rfl|rfl
    · exact W
    · exact (show (2:O)<ω from by exact_mod_cast natCast_lt_omega0 2).trans W
  · exact omega0_pos.trans W

theorem second_coefficient_lt_BHO : secondCoefficientPoint<towerID 1 := by
  rw [towerID_eq_thetaSup]
  exact second_coefficient_lt_svo.trans
    (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)

def arg2 : O := arg+Ω

theorem arg2_form : arg2=Ω*(Ω*ω+2) := by
  rw [arg2,arg_step,d,mul_add,Ordinal.mul_two,add_assoc]

theorem arg2_poly : arg2=poly [ω,2] 0 := by
  rw [arg2_form]
  simp [poly_cons,poly_allzero,opow_one,mul_add,mul_assoc]

theorem second_coefficient_exact_theta : theta stdΩ 2 0 arg2=secondCoefficientPoint := by
  have wn : IsNormal (ω ^ · : O→O) := isNormal_opow one_lt_omega0
  have wp : (0:O)<(ω:O)^(0:O) := by simp
  let l₀ : List O := [ω,2]
  have polyA : arg2=poly l₀ 0 := arg2_poly
  have low : secondCoefficientPoint≤theta stdΩ 2 0 arg2 := by
    rw [second_coefficient_V,arg2_poly]
    exact V_le_theta_poly coeff2_lt_Omega Ω₁_pos
  have Ac : arg2<Ω^ω := by rw [polyA]; exact poly_lt_opow_omega coeff2_lt_Omega Ω₁_pos
  have Bc := second_coefficient_lt_svo.trans svo_lt_Ω₁
  have b1 := (admissible_epsilon second_coefficient_eps).1
  have bp := b1.pos
  have bω := omega_lt_epsilon second_coefficient_eps
  have coeffB : ∀ c∈l₀,c<secondCoefficientPoint := by
    intro c hc
    simp only [l₀,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact bω
    · exact (show (2:O)<ω from by exact_mod_cast natCast_lt_omega0 2).trans bω
  have closedPow : ∀ r<secondCoefficientPoint, (ω:O)^r<secondCoefficientPoint := fun r hr=>
    ((wn.strictMono hr).trans_eq second_coefficient_eps)
  have hull : ∀ {u : O}, C stdΩ 2 0 arg2 secondCoefficientPoint u → PolyLt secondCoefficientPoint u := by
    refine polyLt_of_hull bp Bc.le (principal_of_eps second_coefficient_eps) closedPow ?_
    intro ξ ξA Ξ
    obtain ⟨l',y',ll,yy,rfl⟩ := Ξ (ξA.trans Ac)
    let m := max l'.length l₀.length
    let p := List.replicate (m-l'.length) 0++l'
    let q := List.replicate (m-l₀.length) 0++l₀
    have len : p.length=q.length := by simp only [p,q,List.length_append,List.length_replicate]; omega
    have PB : ∀ c∈p,c<secondCoefficientPoint := by
      intro c hc
      rcases List.mem_append.1 hc with L|L
      · rw [List.eq_of_mem_replicate L]; exact bp
      · exact ll c L
    have QB : ∀ c∈q,c<Ω := by
      intro c hc
      rcases List.mem_append.1 hc with L|L
      · rw [List.eq_of_mem_replicate L]; exact Ω₁_pos
      · exact coeff2_lt_Omega c L
    have pp : poly p y'=poly l' y' := by
      exact poly_pad _ _ _
    have qp : poly q 0=poly l₀ 0 := by
      exact poly_pad _ _ _
    have cmp : poly p y'<poly q 0 := by rw [pp,qp,←polyA]; exact ξA
    have Lex : LexLt p q := by
      rcases (poly_lt_iff_lex len (fun c hc=>(PB c hc).trans Bc) QB (yy.trans Bc) Ω₁_pos).1 cmp with H|⟨_,J⟩
      · exact H
      · exact (not_lt_bot J).elim
    have T : secondCoefficientPoint=V (ω ^ ·) q 0 := by rw [second_coefficient_V]; exact congrFun (V_pad wn wp (m-l₀.length) l₀).symm 0
    have Vt : V (ω ^ ·) p (y'+1)<secondCoefficientPoint := by
      rw [T]
      exact V_lt_of_lexLt wn wp len Lex (fun c hc=>T ▸ PB c hc)
        (T ▸ ((principal_of_eps second_coefficient_eps) yy b1))
    have L := theta_poly_le_V_succ (fun c hc=>(PB c hc).trans Bc) (yy.trans Bc) (Vt.trans Bc)
    rw [pp] at L
    exact L.trans_lt Vt
  have H : ∀ z, C stdΩ 2 0 arg2 secondCoefficientPoint z → z<Ω → z<secondCoefficientPoint := by
    intro z Z zΩ
    have H : z<Ω^ω := zΩ.trans (by simpa only [opow_one] using
      (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
    obtain ⟨l,y,_,Y,rfl⟩ := hull Z H
    rw [poly_allzero (poly_lt_Ω₁_implies_allzero zΩ)]
    exact Y
  exact (theta_le_of_candidate (by decide) ⟨Bc,H,polyA ▸ poly_mem_C bp Bc.le coeffB bp⟩).antisymm
    low

theorem arg2_in_domain : arg2<thetaSup stdΩ 2 1 := by
  have T : arg2<Ω^Ω := by
    rw [arg2_poly]
    exact (poly_lt_opow_omega coeff2_lt_Omega Ω₁_pos).trans
      ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
  exact T.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)

theorem second_coefficient_arg_data :
    argD stdΩ secondCoefficientPoint=arg2 ∧ argE stdΩ secondCoefficientPoint=0 := by
  have Dd : arg2<thetaLimSup stdΩ 1 := arg2_in_domain.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have T : thetaLim stdΩ 0 arg2=secondCoefficientPoint := by
    rw [thetaLim_eq stdLadder (by decide) arg2_in_domain,second_coefficient_exact_theta]
  have D : Ω∣arg2 := arg2_form ▸ dvd_mul_right _ _
  refine ⟨?_,?_⟩
  · rw [←T]
    simpa only [add_zero] using (theta0_argD stdLadder (s:=0) (d:=arg2)
      (by simpa only [add_zero] using Dd) D Ω₁_pos)
  · rw [←T,argE,arg0_thetaLim stdLadder Dd,Ordinal.mod_eq_zero_of_dvd D]

theorem repaired_mu_at_small_coefficient {a : O} (E : IsEps a) (W : a<oneInf stdΩ)
    {k : Nat} (_K : k<3) (D : argD stdΩ a=Ω*(Ω*ω+(k:O))) :
    muBase 1 a=(ω:O)^(a*ω+(k:O)) := by
  let L := stdLadder
  let M := baseLadder (.inr E)
  have L0 : baseΩ a 0<oneInf stdΩ := by rwa [baseΩ_zero]
  obtain ⟨n,P⟩ := iota_omega_shift E
  have I := iotaT_eq L M L0 P
  have dv : (ω:O)∣Ω*ω := dvd_mul_of_dvd_left
    (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (L.principal 1)
      (L.pos 1).ne' omega0_lt_Ω₁.le) _
  have mod : (Ω*ω+(k:O))%ω=(k:O) := by
    obtain ⟨q,Q⟩ := dv
    rw [Q,Ordinal.mul_add_mod_self,Ordinal.mod_eq_of_lt (natCast_lt_omega0 k)]
  have LP : limPart (Ω*ω+(k:O))=Ω*ω := by
    have T := limPart_add_mod (Ω*ω+(k:O))
    rw [mod] at T
    have cancel (x y : O) : ∀ k : Nat,x+(k:O)=y+(k:O) → x=y := by
      intro m
      induction m with
      | zero => intro C; simpa only [Nat.cast_zero,add_zero] using C
      | succ m IH =>
        intro Q
        rw [Nat.cast_succ,←add_assoc,←add_assoc,←Order.succ_eq_add_one,←Order.succ_eq_add_one] at Q
        exact IH (Order.succ_injective Q)
    exact cancel _ _ k T
  have Eq : argD stdΩ a/Ω=Ω*ω+(k:O) := by
    rw [D,Ordinal.mul_div_cancel _ (L.pos 1).ne']
  rw [muBase,baseΩ_one,muOp,Eq,LP,I,chi_mark_mul_omega E,Nat.cast_zero,add_zero,mod]

theorem second_coefficient_repaired_mu :
    muBase 1 secondCoefficientPoint=(ω:O)^(secondCoefficientPoint*ω+2) := by
  simpa only [Nat.cast_two] using repaired_mu_at_small_coefficient second_coefficient_eps
    (second_coefficient_lt_BHO.trans (towerID_lt_W 1)) (k:=2) (by decide)
    (second_coefficient_arg_data.1.trans (arg2_form.trans (by rw [Nat.cast_two])))

theorem first_repaired_overshoot_is_second_coefficient :
    IsLeast {b : O | IsEps b ∧ restartIndex b<muBase 1 b} secondCoefficientPoint := by
  refine ⟨⟨second_coefficient_eps,?_⟩,?_⟩
  · rw [restartIndex,second_coefficient_repaired_mu]
    exact (isNormal_opow one_lt_omega0).strictMono ((add_lt_add_iff_left _).2 one_lt_two)
  intro b ⟨E,S⟩
  by_contra! BS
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
    have L := repaired_mu_le_cycle_of_coefficient_le E BW D
    have J : b^ω≤restartIndex b := by
      rw [restartIndex,←show (ω:O)^(b*ω)=b^ω by rw [opow_mul,E]]
      exact (isNormal_opow one_lt_omega0).monotone (lt_add_one (b*ω)).le
    exact S.not_ge (L.trans J)
  · have D : argD stdΩ b=Ω*(Ω*ω+((1:Nat):O)) := by
      simpa only [Nat.cast_one] using EQ.trans (by rw [arg_step,d,mul_add_one])
    exact S.ne (by simpa only [restartIndex,Nat.cast_one] using (repaired_mu_at_small_coefficient E BW (by decide) D).symm)

#print axioms second_coefficient_V
#print axioms second_coefficient_exact_theta
#print axioms second_coefficient_repaired_mu
#print axioms first_repaired_overshoot_is_second_coefficient
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootArithmetic
