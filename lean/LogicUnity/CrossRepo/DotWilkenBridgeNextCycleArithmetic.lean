import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleNative
import LogicUnity.CrossRepo.DotWilkenBridgeBeforeFirstRestartBranch

namespace LogicUnity.CrossRepo.DotWilkenBridgeNextCycleArithmetic
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open HeightThetaSvo hiding O
open FiniteArityVeblen
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (Ω point point_lt_smallVeblen)
open DotWilkenBridgeBeforeFirstRestartBranch
open Wilken2021W22Witness
open DotWilkenHeight
noncomputable section
local notation "Ω₁" => stdΩ 1
set_option maxHeartbeats 2800000

/-- A nonconstant finite polynomial collapse is a member of the
matching Veblen range, and it strictly exceeds its ordinal residue. -/
private theorem G_eq_V (i : O) : G i=V (ω^·) [ω,0] i := by
  simp [G,V,FiniteArityVeblen.sec_zero_len,veblenWith_zero]

private theorem arg_polynomial (i : O) : poly [ω,0] i=Ω*(Ω*ω)+i := by
  simp [poly_cons,poly_allzero,opow_one,mul_assoc]

theorem theta_poly_in_range_above_residue {l : List O} {x : O}
    (hl : ∀ c∈l,c<Ω₁) (hx : x<Ω₁) (NZ : ∃ c∈l,c≠0) :
    theta stdΩ 2 0 (poly l x) ∈ Set.range (V (ω^·) l) ∧
      x<theta stdΩ 2 0 (poly l x) := by
  let α := poly l x
  have hΩ₁_le : Ω₁≤α := Ω₁_le_poly_of_exists_ne_zero (y:=x) NZ
  have hα_lt : α<Ω₁^(ω:O) := poly_lt_opow_omega hl hx
  set T := theta stdΩ 2 0 α
  have hT_lt : T < Ω₁ := theta_std_two_zero_lt_Ω₁ (poly_mem_C Ω₁_pos le_rfl hl hx)
  have hT_prin : IsPrincipal (· + ·) T := theta_principal (by omega) stdLadder
  have hT_pos : (0 : O) < T :=
    zero_lt_one.trans_le (by simpa [stdΩ] using Omega_le_theta (by omega) stdLadder (α := α))
  have h1_lt_T : (1 : O) < T := by
    have h0_lt : (0 : O) < α := Ω₁_pos.trans_le hΩ₁_le
    have h0_eq : theta stdΩ 2 0 0 = 1 := theta_zero (by omega) stdLadder
    rw [← h0_eq]
    exact theta_lt_theta (by omega) h0_lt hT_lt (Hull.lowβ hT_pos)
      (theta_std_two_zero_lt_Ω₁ (Hull.lowβ Ω₁_pos))
  have hT_lim : Order.IsSuccLimit T := isSuccLimit_of_principal_of_one_lt hT_prin h1_lt_T
  have hT_opow : ∀ r < T, ω ^ r < T := by
    intro r hr
    have hr_Ω₁ : r < Ω₁ := hr.trans hT_lt
    have hr_α : r < α := hr_Ω₁.trans_le hΩ₁_le
    exact (opow_le_theta_std_two_zero r hr_Ω₁).trans_lt
      (theta_lt_theta (by omega) hr_α hT_lt (Hull.lowβ hr)
        (theta_std_two_zero_lt_Ω₁ (Hull.lowβ hr_Ω₁)))
  have hPoly_C : ∀ {u : O}, C stdΩ 2 0 α T u → PolyLt T u := by
    refine polyLt_of_hull hT_pos hT_lt.le hT_prin hT_opow ?_
    intro ξ hξ hPξ
    obtain ⟨l', y', hl', hy', rfl⟩ := hPξ (hξ.trans hα_lt)
    exact theta_lt_theta (by omega) hξ hT_lt
      (poly_mem_C hT_pos hT_lt.le hl' hy')
      (theta_std_two_zero_lt_Ω₁ (poly_mem_C Ω₁_pos le_rfl
        (fun c hc => (hl' c hc).trans hT_lt) (hy'.trans hT_lt)))
  -- Since `α ∈ C stdΩ 2 0 α T`, all base-`Ω₁` coefficients of `α = poly l x` are `< T`.
  obtain ⟨l', y', hl', hy', hα_eq'⟩ := hPoly_C (self_mem (by omega) hT_lt) hα_lt
  have hcoeffs : (∀ c ∈ l, c < T) ∧ x < T := by
    let m := max l.length l'.length
    let l_pad := List.replicate (m - l.length) 0 ++ l
    let l'_pad := List.replicate (m - l'.length) 0 ++ l'
    have hlen : l_pad.length = l'_pad.length := by
      simp only [l_pad, l'_pad, List.length_append, List.length_replicate]; omega
    have hpeq : poly l_pad x = poly l'_pad y' := by
      rw [poly_pad, poly_pad, ← hα_eq']
    have hlp_Ω₁ : ∀ c ∈ l_pad, c < Ω₁ := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rw [List.eq_of_mem_replicate hc]; exact Ω₁_pos
      · exact hl c hc
    have hl'p_T : ∀ c ∈ l'_pad, c < T := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rw [List.eq_of_mem_replicate hc]; exact hT_pos
      · exact hl' c hc
    obtain ⟨heq_l, heq_y⟩ := (poly_eq_iff hlen hlp_Ω₁
      (fun c hc => (hl'p_T c hc).trans hT_lt) hx (hy'.trans hT_lt)).mp hpeq
    refine ⟨fun c hc => ?_, heq_y ▸ hy'⟩
    have hc' : c ∈ l'_pad := heq_l ▸ List.mem_append_right _ hc
    exact hl'p_T c hc'
  have hT_range : T ∈ Set.range (V (ω ^ ·) l) := by
    refine mem_range_V_of_closed hT_lim hT_opow hcoeffs.1 ?_
    intro R y hRlen hRlex hR_lt hy_lt
    have hR_Ω₁ : ∀ c ∈ R, c < Ω₁ := fun c hc => (hR_lt c hc).trans hT_lt
    have hy_Ω₁ : y < Ω₁ := hy_lt.trans hT_lt
    have hlt_α : poly R y < α := by
      change poly R y < poly l x
      exact poly_lt_of_lexLt hRlen hRlex hR_Ω₁ hl hy_Ω₁ hx
    have hle_θ : V (ω ^ ·) R y ≤ theta stdΩ 2 0 (poly R y) :=
      V_le_theta_poly hR_Ω₁ hy_Ω₁
    have hθ_lt_T : theta stdΩ 2 0 (poly R y) < T :=
      theta_lt_theta (by omega) hlt_α hT_lt
        (poly_mem_C hT_pos hT_lt.le hR_lt hy_lt)
        (theta_std_two_zero_lt_Ω₁ (poly_mem_C Ω₁_pos le_rfl hR_Ω₁ hy_Ω₁))
    exact hle_θ.trans_lt hθ_lt_T
  exact ⟨hT_range,hcoeffs.2⟩

theorem first_cycle_after_point_theta :
    theta stdΩ 2 0 (poly [ω,0] point)=G (point+1) := by
  have C : ∀ c∈([ω,0] : List O),c<Ω₁ := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact omega0_lt_Ω₁
    · exact Ω₁_pos
  have P := point_lt_smallVeblen.trans svo_lt_Ω₁
  have P1 := stdLadder.add_one_lt (m:=0) P
  obtain ⟨⟨i,I⟩,L⟩ := theta_poly_in_range_above_residue C P ⟨ω,by simp,omega0_ne_zero⟩
  rw [←G_eq_V] at I
  have PI : point < i := G_normal.strictMono.lt_iff_lt.1
    ((show G point=point from nextCheck_fixed).trans_lt (L.trans_eq I.symm))
  have U : G (point+1)<Ω₁ := (G_eq_V _).trans_lt ((V_le_theta_poly C P1).trans_lt
    (theta_std_two_zero_lt_Ω₁ (poly_mem_C Ω₁_pos le_rfl C P1)))
  have Top := theta_poly_le_V_succ C P (G_eq_V _ ▸ U)
  rw [←G_eq_V] at Top
  exact Top.antisymm ((G_normal.monotone (add_one_le_of_lt PI)).trans_eq I)

theorem first_cycle_after_point_repaired_exact :
    G (point+1)<towerID 1 ∧ muBase 1 (G (point+1))=(G (point+1))^ω := by
  let i := point
  let b := G (i+1)
  let M := baseLadder (.inr (G_eps (i+1)))
  have E : IsEps b := G_eps (i+1)
  have b1 := one_lt_of_eps E
  have ib : i<b := (show G i=i from nextCheck_fixed).symm.trans_lt (G_normal.strictMono (lt_add_one i))
  let d : O := Ω*(Ω*ω)
  have V : theta stdΩ 2 0 (d+i)=b := by
    rw [←arg_polynomial]
    exact first_cycle_after_point_theta
  have Xi : i<Ω := point_lt_smallVeblen.trans svo_lt_Ω₁
  have T : d+i<Ω^Ω := by
    rw [←arg_polynomial]
    have C : ∀ c∈([ω,0] : List O),c<Ω := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro c (rfl|rfl)
      · exact omega0_lt_Ω₁
      · exact stdLadder.pos 1
    exact (poly_lt_opow_omega C Xi).trans ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
  have Td : d+i<thetaSup stdΩ 2 1 := T.trans
    (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)
  have Dd : d+i<thetaLimSup stdΩ 1 := Td.trans_le
    (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have S : thetaLim stdΩ 0 (d+i)=b := by rw [thetaLim_eq stdLadder (by decide) Td,V]
  have CS : ∀ c∈([ω,0] : List O), c<LogicUnity.Lanes.AstraA6.smallVeblenOrdinal := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · have B := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps DotWilkenBridgeSecondTowerTheta.point_eps)
      rw [opow_one,DotWilkenBridgeSecondTowerTheta.point_eps] at B
      exact B.trans point_lt_smallVeblen
    · exact (one_lt_of_eps DotWilkenBridgeSecondTowerTheta.point_eps).pos.trans point_lt_smallVeblen
  have CX : ∀ c∈([ω,0] : List O),c<Ω := fun c C=>(CS c C).trans svo_lt_Ω₁
  have bS : b<LogicUnity.Lanes.AstraA6.smallVeblenOrdinal := by
    rw [←V,←arg_polynomial,←theta_std_two_zero_opow_omega]
    apply theta_lt_theta (by decide) (poly_lt_opow_omega CX Xi) _ _ _
    · rw [theta_std_two_zero_opow_omega]
      exact svo_lt_Ω₁
    · rw [theta_std_two_zero_opow_omega]
      exact poly_mem_C ((one_lt_of_eps DotWilkenBridgeSecondTowerTheta.point_eps).pos.trans point_lt_smallVeblen)
        svo_lt_Ω₁.le CS point_lt_smallVeblen
    · exact theta_std_two_zero_lt_Ω₁ (poly_mem_C Ω₁_pos le_rfl CX Xi)
  have bw := bS.trans svo_lt_oneInf
  have hi : baseΩ b 0<oneInf stdΩ := by rwa [baseΩ_zero]
  have D : argD stdΩ b=d := by
    rw [←S]
    exact theta0_argD stdLadder Dd (dvd_mul_right _ _) Xi
  have Q : d/Ω=Ω*ω := Ordinal.mul_div_cancel _ (stdLadder.pos 1).ne'
  have dv : (ω:O)∣Ω*ω := dvd_mul_of_dvd_left
    (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (stdLadder.principal 1)
      (stdLadder.pos 1).ne' omega0_lt_Ω₁.le) _
  have Z := Ordinal.mod_eq_zero_of_dvd dv
  have lp : limPart (Ω*ω)=Ω*ω := by simpa only [Z,add_zero] using limPart_add_mod (Ω*ω)
  have J : IT stdΩ (baseΩ b) 1 (Ω*ω) (b*ω) := by
    have x := IT.theta (n:=0) (k:=0) (Ω:=stdΩ) (Ωα:=baseΩ b)
      ((stdLadder.one_lt 0).trans ((stdLadder.lt_succ 1).trans (Omega_lt_thetaLimSup stdLadder 1)))
      (IT.par (by simpa only [baseΩ_zero] using b1))
    rw [thetaLim_one_general stdLadder,thetaLim_one_general M,baseΩ_zero] at x
    exact x
  have C : chi (baseΩ b) (b*ω)=0 := by
    have AL : b+1<(baseΩ b) 1 := M.add_one_lt (by simpa only [baseΩ_zero] using M.lt_succ 0)
    have e : ω^(b+1)=b*ω := by rw [opow_add_one,show (ω:O)^b=b from E]
    rw [←e,chi_opow M E AL,chi_add M _ one_ne_zero]
    exact chi_of_lt (by simpa only [baseΩ_zero] using b1)
  refine ⟨?_,?_⟩
  · rw [towerID_eq_thetaSup]
    exact bS.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)
  change muBase 1 b=b^ω
  rw [muBase,baseΩ_one,muOp,D,Q,lp,iotaT_eq stdLadder M hi J,C,Nat.cast_zero,add_zero,Z,add_zero,
    opow_mul,E]

#print axioms theta_poly_in_range_above_residue
#print axioms first_cycle_after_point_theta
#print axioms first_cycle_after_point_repaired_exact
end
end LogicUnity.CrossRepo.DotWilkenBridgeNextCycleArithmetic
