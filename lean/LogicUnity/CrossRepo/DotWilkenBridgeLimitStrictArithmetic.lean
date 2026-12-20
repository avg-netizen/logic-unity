import LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictNative
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictFull
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictNative
import LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictSolved
import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleArithmetic

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictArithmetic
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
open DotWilkenBridgeLimitStrictNative DotWilkenBridgeFiniteStrictArithmetic
open private omega_wilken_logend from LogicUnity.CrossRepo.DotWilkenBridgeFirstOrdinaryLimitFull
noncomputable section
set_option maxHeartbeats 2600000

theorem limitStrict_V : limitStrict=V (ω^·) [ω,1] ω := by
  rw [show V (ω^·) [ω,1] ω=veblenWith G 1 ω by simp [G,V,FiniteArityVeblen.sec_zero_len],
    veblenWith_one G_normal]
  rfl

theorem limitStrict_lt_smallVeblen : limitStrict<smallVeblenOrdinal := by
  have W := (omega_lt_epsilon point_eps).trans point_lt_smallVeblen
  rw [limitStrict_V]
  apply V_lt_svo
  · intro c H
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    rcases H with rfl|rfl
    · exact W
    · exact one_lt_omega0.trans W
  · exact W

theorem limitStrict_lt_BHO : limitStrict<towerID 1 := by
  rw [towerID_eq_thetaSup]
  exact limitStrict_lt_smallVeblen.trans
    (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)

theorem limit_strict_arg_poly : arg+(ω:O)=poly [ω,1] ω := by
  rw [arg_poly]
  simp [poly_cons,poly_allzero,add_assoc]

theorem limit_strict_exact_theta :
    theta stdΩ 2 0 (arg+(ω:O))=limitStrict := by
  have wn : IsNormal (ω ^ · : O→O) := isNormal_opow one_lt_omega0
  have wp : (0:O)<(ω:O)^(0:O) := by simp
  let l₀ : List O := [ω,1]
  have polyA : arg+(ω:O)=poly l₀ (ω:O) := limit_strict_arg_poly
  have low : (limitStrict)≤theta stdΩ 2 0 (arg+(ω:O)) := by
    rw [limitStrict_V,limit_strict_arg_poly]
    exact V_le_theta_poly coeff_lt_Omega omega0_lt_Ω₁
  have Ac : arg+(ω:O)<Ω^ω := by rw [polyA]; exact poly_lt_opow_omega coeff_lt_Omega omega0_lt_Ω₁
  have Bc := limitStrict_lt_smallVeblen.trans svo_lt_Ω₁
  have b1 := (admissible_epsilon limit_strict_eps).1
  have bp := b1.pos
  have bω := omega_lt_epsilon limit_strict_eps
  have coeffB : ∀ c∈l₀,c<(limitStrict) := by
    intro c hc
    simp only [l₀,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact bω
    · exact b1
  have closedPow : ∀ r<(limitStrict), (ω:O)^r<(limitStrict) := fun r hr=>
    ((wn.strictMono hr).trans_eq limit_strict_eps)
  have hull : ∀ {u : O}, C stdΩ 2 0 (arg+(ω:O)) (limitStrict) u → PolyLt (limitStrict) u := by
    refine polyLt_of_hull bp Bc.le (principal_of_eps limit_strict_eps) closedPow ?_
    intro ξ ξA Ξ
    obtain ⟨l',y',ll,yy,rfl⟩ := Ξ (ξA.trans Ac)
    let m := max l'.length l₀.length
    let p := List.replicate (m-l'.length) 0++l'
    let q := List.replicate (m-l₀.length) 0++l₀
    have len : p.length=q.length := by simp only [p,q,List.length_append,List.length_replicate]; omega
    have PB : ∀ c∈p,c<(limitStrict) := by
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
    have qp : poly q (ω:O)=poly l₀ (ω:O) := by
      exact poly_pad _ _ _
    have cmp : poly p y'<poly q (ω:O) := by rw [pp,qp,←polyA]; exact ξA
    rcases (poly_lt_iff_lex len (fun c hc=>(PB c hc).trans Bc) QB (yy.trans Bc) omega0_lt_Ω₁).1 cmp with Lex|⟨Eq,J⟩
    · have T : (limitStrict)=V (ω ^ ·) q (ω:O) := by rw [limitStrict_V]; exact congrFun (V_pad wn wp (m-l₀.length) l₀).symm (ω:O)
      have Vt : V (ω ^ ·) p (y'+1)<(limitStrict) := by
        rw [T]
        exact V_lt_of_lexLt wn wp len Lex (fun c hc=>T ▸ PB c hc)
          (T ▸ ((principal_of_eps limit_strict_eps) yy b1))
      have L := theta_poly_le_V_succ (fun c hc=>(PB c hc).trans Bc) (yy.trans Bc) (Vt.trans Bc)
      rw [pp] at L
      exact L.trans_lt Vt
    · obtain ⟨k,K⟩ := Ordinal.lt_omega0.1 J
      have F : poly l' y'=arg+(k:O) := by rw [←pp,Eq,poly_pad,K,finite_strict_arg_poly]
      rw [F,finite_strict_exact_theta k]
      exact (isNormal_deriv G).strictMono (natCast_lt_omega0 k)
  have H : ∀ z, C stdΩ 2 0 (arg+(ω:O)) (limitStrict) z → z<Ω → z<(limitStrict) := by
    intro z Z zΩ
    have H : z<Ω^ω := zΩ.trans (by simpa only [opow_one] using
      (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
    obtain ⟨l,y,_,Y,rfl⟩ := hull Z H
    rw [poly_allzero (poly_lt_Ω₁_implies_allzero zΩ)]
    exact Y
  exact (theta_le_of_candidate (by decide) ⟨Bc,H,polyA ▸ poly_mem_C bp Bc.le coeffB bω⟩).antisymm
    low




theorem limit_strict_argument_in_domain : arg+(ω:O)<thetaSup stdΩ 2 1 := by
  have Q : arg+(ω:O)<Ω^Ω := by
    rw [limit_strict_arg_poly]
    exact (poly_lt_opow_omega coeff_lt_Omega omega0_lt_Ω₁).trans
      ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
  exact Q.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)

theorem limit_strict_argD : argD stdΩ (limitStrict)=arg := by
  have Dd := limit_strict_argument_in_domain.trans_le
    (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have S : thetaLim stdΩ 0 (arg+(ω:O))=(limitStrict) := by
    rw [thetaLim_eq stdLadder (by decide) limit_strict_argument_in_domain,limit_strict_exact_theta]
  rw [←S]
  exact theta0_argD stdLadder Dd (by rw [arg_step]; exact dvd_add (dvd_mul_right _ _) (dvd_refl _)) omega0_lt_Ω₁

theorem limit_strict_repaired_mu : muBase 1 (limitStrict)=(limitStrict)^ω*ω := by
  let L := stdLadder
  have E := limit_strict_eps
  let M := baseLadder (.inr E)
  have argD_eq := limit_strict_argD
  have form : arg=Ω*(Ω*ω+1) := by rw [arg_step,d,mul_add_one]
  have aI : (limitStrict)<oneInf stdΩ := (limitStrict_lt_smallVeblen).trans svo_lt_oneInf
  have a1 := one_lt_of_eps E
  have P : ∃ k, IT stdΩ (baseΩ (limitStrict)) k (Ω*ω) ((limitStrict)*ω) := by
    refine ⟨1,?_⟩
    have x := IT.theta (n:=0) (k:=0) (Ω:=stdΩ) (Ωα:=baseΩ (limitStrict))
      ((L.one_lt 0).trans ((L.lt_succ 1).trans (Omega_lt_thetaLimSup L 1)))
      (IT.par (by simpa only [baseΩ_zero] using a1))
    rw [thetaLim_one_general L,thetaLim_one_general M,baseΩ_zero] at x
    exact x
  obtain ⟨k,H⟩ := P
  have iota := iotaT_eq L M aI H
  have ch : chi (baseΩ (limitStrict)) ((limitStrict)*ω)=0 := by
    have aL : (limitStrict)+1<(baseΩ (limitStrict)) 1 := M.add_one_lt (by simpa only [baseΩ_zero] using M.lt_succ 0)
    have C : ω^((limitStrict)+1)=(limitStrict)*ω := by rw [opow_add_one,E]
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
  change ω^(iotaT stdΩ (baseΩ (limitStrict)) (limPart (Ω*ω+1)) +
    ↑(chi (baseΩ (limitStrict)) (iotaT stdΩ (baseΩ (limitStrict)) (limPart (Ω*ω+1)))) + (Ω*ω+1)%ω)=_
  rw [lp,iota,ch,Nat.cast_zero,add_zero,md,opow_add_one,opow_mul,E]


theorem limit_strict_theta_and_argE :
    thetaLim stdΩ 0 (arg+(ω:O))=limitStrict ∧ argE stdΩ (limitStrict)=(ω:O) := by
  have D := limit_strict_argument_in_domain.trans_le
    (Ordinal.le_iSup (fun m=>thetaSup stdΩ (m+2) 1) 0)
  have S : thetaLim stdΩ 0 (arg+(ω:O))=limitStrict := by
    rw [thetaLim_eq stdLadder (by decide) limit_strict_argument_in_domain,limit_strict_exact_theta]
  refine ⟨S,?_⟩
  rw [←S,argE,arg0_thetaLim stdLadder D]
  exact (lvl_split0 stdLadder (by rw [arg_step]; exact dvd_add (dvd_mul_right _ _) (dvd_refl _))
    omega0_lt_Ω₁).2


theorem limit_strict_zeta : zetaDeg stdΩ limitStrict=1 := by
  have NS : ¬IsSupPt stdΩ arg ω := by
    intro H
    have B := H 0 omega0_pos
    rw [add_zero,thetaLim_eq stdLadder (by decide) arg_lt_sup,point_exact_theta] at B
    exact (omega_lt_epsilon point_eps).not_ge B
  unfold zetaDeg
  rw [limit_strict_argD,limit_strict_theta_and_argE.2,if_neg NS,omega_wilken_logend]

#print axioms limit_strict_exact_theta
#print axioms limit_strict_repaired_mu
#print axioms limit_strict_zeta
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictArithmetic
