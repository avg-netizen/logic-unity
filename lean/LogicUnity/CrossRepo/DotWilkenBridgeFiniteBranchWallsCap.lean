import LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakExactSet
import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootSolved
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictArithmetic

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsCap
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
noncomputable section
set_option maxHeartbeats 2500000

def limitArg : O := Ω*(Ω*ω+ω)

theorem limit_point_V : limitBranchPoint=V (ω^·) [ω,ω] 0 := by
  simp [limitBranchPoint,G,V,FiniteArityVeblen.sec_zero_len]

theorem limit_arg_poly : limitArg=poly [ω,ω] 0 := by
  simp [limitArg,poly_cons,poly_allzero,opow_one,mul_add,mul_assoc]

private theorem limit_coeff_lt_Omega : ∀ c∈([ω,ω] : List O),c < Ω := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl) <;> exact omega0_lt_Ω₁

theorem limit_coefficient_exact_theta : theta stdΩ 2 0 limitArg=limitBranchPoint := by
  have wn : IsNormal (ω ^ · : O→O) := isNormal_opow one_lt_omega0
  have wp : (0:O)<(ω:O)^(0:O) := by simp
  let l₀ : List O := [ω,ω]
  have polyA : limitArg=poly l₀ 0 := limit_arg_poly
  have low : limitBranchPoint ≤ theta stdΩ 2 0 limitArg := by
    rw [limit_point_V,limit_arg_poly]
    exact V_le_theta_poly limit_coeff_lt_Omega Ω₁_pos
  have Ac : limitArg < Ω^ω := by rw [polyA]; exact poly_lt_opow_omega limit_coeff_lt_Omega Ω₁_pos
  have Bc := limit_branch_point_below_svo.trans svo_lt_Ω₁
  have b1 := (admissible_epsilon limit_branch_eps).1
  have bp := b1.pos
  have bω := omega_lt_epsilon limit_branch_eps
  have coeffB : ∀ c∈l₀,c < limitBranchPoint := by
    intro c hc
    simp only [l₀,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact bω
    · exact bω
  have closedPow : ∀ r < limitBranchPoint, (ω:O)^r < limitBranchPoint := fun r hr=>
    ((wn.strictMono hr).trans_eq limit_branch_eps)
  have hull : ∀ {u : O}, C stdΩ 2 0 limitArg limitBranchPoint u → PolyLt limitBranchPoint u := by
    refine polyLt_of_hull bp Bc.le (principal_of_eps limit_branch_eps) closedPow ?_
    intro ξ ξA Ξ
    obtain ⟨l',y',ll,yy,rfl⟩ := Ξ (ξA.trans Ac)
    let m := max l'.length l₀.length
    let p := List.replicate (m-l'.length) 0++l'
    let q := List.replicate (m-l₀.length) 0++l₀
    have len : p.length=q.length := by simp only [p,q,List.length_append,List.length_replicate]; omega
    have PB : ∀ c∈p,c < limitBranchPoint := by
      intro c hc
      rcases List.mem_append.1 hc with L|L
      · rw [List.eq_of_mem_replicate L]; exact bp
      · exact ll c L
    have QB : ∀ c∈q,c < Ω := by
      intro c hc
      rcases List.mem_append.1 hc with L|L
      · rw [List.eq_of_mem_replicate L]; exact Ω₁_pos
      · exact limit_coeff_lt_Omega c L
    have pp : poly p y'=poly l' y' := by
      exact poly_pad _ _ _
    have qp : poly q 0=poly l₀ 0 := by
      exact poly_pad _ _ _
    have cmp : poly p y'<poly q 0 := by rw [pp,qp,←polyA]; exact ξA
    have Lex : LexLt p q := by
      rcases (poly_lt_iff_lex len (fun c hc=>(PB c hc).trans Bc) QB (yy.trans Bc) Ω₁_pos).1 cmp with H|⟨_,J⟩
      · exact H
      · exact (not_lt_bot J).elim
    have T : limitBranchPoint=V (ω ^ ·) q 0 := by rw [limit_point_V]; exact congrFun (V_pad wn wp (m-l₀.length) l₀).symm 0
    have Vt : V (ω ^ ·) p (y'+1) < limitBranchPoint := by
      rw [T]
      exact V_lt_of_lexLt wn wp len Lex (fun c hc=>T ▸ PB c hc)
        (T ▸ ((principal_of_eps limit_branch_eps) yy b1))
    have L := theta_poly_le_V_succ (fun c hc=>(PB c hc).trans Bc) (yy.trans Bc) (Vt.trans Bc)
    rw [pp] at L
    exact L.trans_lt Vt
  have H : ∀ z, C stdΩ 2 0 limitArg limitBranchPoint z → z < Ω → z < limitBranchPoint := by
    intro z Z zΩ
    have H : z < Ω^ω := zΩ.trans (by simpa only [opow_one] using
      (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
    obtain ⟨l,y,_,Y,rfl⟩ := hull Z H
    rw [poly_allzero (poly_lt_Ω₁_implies_allzero zΩ)]
    exact Y
  exact (theta_le_of_candidate (by decide) ⟨Bc,H,polyA ▸ poly_mem_C bp Bc.le coeffB bp⟩).antisymm
    low

theorem limitArg_in_domain : limitArg < thetaSup stdΩ 2 1 := by
  have T : limitArg < Ω^Ω := by
    rw [limit_arg_poly]
    exact (poly_lt_opow_omega limit_coeff_lt_Omega Ω₁_pos).trans
      ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
  exact T.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)

theorem limit_coefficient_arg_data :
    argD stdΩ limitBranchPoint=limitArg ∧ argE stdΩ limitBranchPoint=0 := by
  have Dd : limitArg < thetaLimSup stdΩ 1 := limitArg_in_domain.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have T : thetaLim stdΩ 0 limitArg=limitBranchPoint := by
    rw [thetaLim_eq stdLadder (by decide) limitArg_in_domain,limit_coefficient_exact_theta]
  have D : Ω∣limitArg := dvd_mul_right _ _
  refine ⟨?_,?_⟩
  · rw [←T]
    simpa only [add_zero] using (theta0_argD stdLadder (s:=0) (d:=limitArg)
      (by simpa only [add_zero] using Dd) D Ω₁_pos)
  · rw [←T,argE,arg0_thetaLim stdLadder Dd,Ordinal.mod_eq_zero_of_dvd D]

theorem limit_argument_closed : UpperClosed stdΩ 0 limitArg := by
  have D : UpperClosed stdΩ 0 d := by
    rw [←d_expr]
    exact .theta (by decide)
      ((stdLadder.add_one_lt (stdLadder.lt_succ 1)).trans (Omega_lt_thetaLimSup stdLadder 1))
      (.sum (UpperClosed.omega stdLadder (m:=0) (k:=1) (by decide)) (.small le_rfl))
  have W : UpperClosed stdΩ 0 (Ω*ω) := by
    rw [←thetaLim_one_general stdLadder]
    exact .theta (by decide) ((stdLadder.one_lt 0).trans
      ((stdLadder.lt_succ 1).trans (Omega_lt_thetaLimSup stdLadder 1))) (.small le_rfl)
  rw [limitArg,mul_add,←show d=Ω*(Ω*ω) from rfl]
  exact .sum D W

theorem repaired_limit_mu :
    muBase 1 limitBranchPoint=limitPhaseIndex limitBranchPoint := by
  let a := limitBranchPoint
  let L := stdLadder
  have E := limit_branch_eps
  let M := baseLadder (.inr E)
  have W : a < oneInf stdΩ := limit_branch_below_BHO.trans (towerID_lt_W 1)
  have L0 : baseΩ a 0 < oneInf stdΩ := by rwa [baseΩ_zero]
  obtain ⟨n,P⟩ := iota_omega_shift E
  have aω := omega_lt_epsilon E
  have T : IT stdΩ (baseΩ a) 0 ω ω := IT.par (by simpa only [baseΩ_zero] using aω)
  obtain ⟨k,K⟩ := IT.add_dom L M L0 ω P T
  have I := iotaT_eq L M L0 K
  have dv : (ω:O)∣Ω*ω+ω := dvd_add (dvd_mul_of_dvd_left
    (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (L.principal 1)
      (L.pos 1).ne' omega0_lt_Ω₁.le) _) (dvd_refl _)
  have Mod := Ordinal.mod_eq_zero_of_dvd dv
  have LP : limPart (Ω*ω+ω)=Ω*ω+ω := by simpa only [Mod,add_zero] using limPart_add_mod (Ω*ω+ω)
  have C : chi (baseΩ a) (a*ω+ω)=0 := by
    rw [chi_add M _ omega0_ne_zero]
    exact chi_of_lt (by simpa only [baseΩ_zero] using aω)
  have Eq : argD stdΩ a/Ω=Ω*ω+ω := by
    rw [limit_coefficient_arg_data.1,limitArg,Ordinal.mul_div_cancel _ (L.pos 1).ne']
  change muBase 1 a=(ω:O)^(a*ω+ω)
  rw [muBase,baseΩ_one,muOp,Eq,LP,I,C,Nat.cast_zero,add_zero,Mod,add_zero]

theorem repaired_weak_below_limit_is_on_G {b : O} (E : IsEps b)
    (B : b < limitBranchPoint) (S : b^ω ≤ muBase 1 b) : b∈Set.range G := by
  have BW := B.trans (limit_branch_below_BHO.trans (towerID_lt_W 1))
  have BI : b < infOp 1 := by rwa [infOp_one]
  have B1 := one_lt_of_eps E
  have H : IsTheta0 stdΩ b := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) B1.le BI
  obtain ⟨bd,_,bv⟩ := H.spec stdLadder
  have Dd : limitArg < thetaLimSup stdΩ 1 := limitArg_in_domain.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have T : thetaLim stdΩ 0 limitArg=limitBranchPoint := by
    rw [thetaLim_eq stdLadder (by decide) limitArg_in_domain,limit_coefficient_exact_theta]
  have C := limit_argument_closed
  have ST := UpperClosed.star_le stdLadder C (TLim_mono stdLadder (C.tlimZero stdLadder) 1 (by decide))
  have K := (thetaLim_lt_thetaLim_iff stdLadder bd Dd).1 (bv.trans_lt (B.trans_eq T.symm))
  have L := (K.resolve_right (fun X=>B1.not_ge (bv.symm.trans_le (X.trans ST)))).1
  have D : argD stdΩ b < limitArg := (le_self_add.trans (argD_add_argE b).le).trans_lt L
  have U : d ≤ argD stdΩ b := le_of_not_gt fun X=>
    (repaired_mu_lt_cycle_of_coefficient_lt E BW X).not_ge S
  obtain ⟨q,Q⟩ := (lvl_dvd 0 (arg0 stdΩ b) : Ω∣argD stdΩ b)
  have Qa : Ω*ω ≤ q := (mul_le_mul_iff_right₀ Ω₁_pos).1 (by rw [←Q]; exact U)
  have Qb : q < Ω*ω+ω := (mul_lt_mul_iff_right₀ Ω₁_pos).1 (by rw [←Q]; exact D)
  obtain ⟨r,R⟩ := exists_add_of_le Qa
  have Rω : r < ω := (add_lt_add_iff_left _).1 (R.symm.trans_lt Qb)
  obtain ⟨m,N⟩ := Ordinal.lt_omega0.1 Rω
  have A : argD stdΩ b=branchArg m := by
    change argD stdΩ b=Ω*q at Q
    rw [Q,R,N,branchArg]
  have BX : b < Ω := B.trans (limit_branch_point_below_svo.trans svo_lt_Ω₁)
  have XE := (argE_lt_self stdLadder H).trans B
  have F := finite_arg_data_of_collapse (m:=m) XE (rfl : collapse m (argE stdΩ b)=collapse m (argE stdΩ b))
  have EQ : collapse m (argE stdΩ b)=b := by
    rw [←F.1,←A,argD_add_argE]
    exact bv
  have Range := (collapse_range_and_residue (m:=m) XE).1
  rw [EQ] at Range
  obtain ⟨i,I⟩ := Range
  cases m with
  | zero =>
    exact ⟨i,by simpa only [branch,Nat.cast_zero,veblenWith_zero] using I⟩
  | succ m =>
    exact ⟨b,by rw [←I]; simpa only [branch,Nat.cast_zero,veblenWith_zero] using
      branch_fixed_by_earlier (k:=0) (l:=m+1) (Nat.succ_pos m) i⟩

#print axioms limit_coefficient_exact_theta
#print axioms repaired_limit_mu
#print axioms repaired_weak_below_limit_is_on_G
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsCap
