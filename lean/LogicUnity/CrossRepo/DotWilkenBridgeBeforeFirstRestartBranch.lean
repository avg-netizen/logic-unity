import LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
import LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower
import LogicUnity.CrossRepo.HeightThetaSvo

namespace LogicUnity.CrossRepo.DotWilkenBridgeBeforeFirstRestartBranch
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open HeightThetaSvo hiding O
open LogicUnity.CrossRepo.FiniteArityVeblen (Sec V LexLt V_pad)
open DotWilkenBridgeSecondTowerTheta (Ω point point_lt_smallVeblen)
open DotWilkenBridgeNativeSecondTower (G G_eps G_normal G_admits_limit)
open DotWilkenBridgeFirstRestartUpper (first_native_restart_le_point)
open Wilken2021W22Witness
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2700000

private theorem G_eq_V (i : O) : G i=V (ω^·) [ω,0] i := by
  simp [G,V,FiniteArityVeblen.sec_zero_len,veblenWith_zero]

private theorem arg_polynomial (i : O) : poly [ω,0] i=Ω*(Ω*ω)+i := by
  simp [poly_cons,poly_allzero,opow_one,mul_assoc]

private theorem i_lt_G_before_fixed {i : O} (I : G i<point) : i<G i := by
  have le : i ≤ G i := G_normal.strictMono.le_apply
  refine le.lt_of_ne ?_
  intro E
  have F : G i=i := E.symm
  have point_le : point ≤ i := by
    change deriv G 0 ≤ i
    rw [deriv_zero_right]
    apply nfp_le
    intro n
    induction n with
    | zero => exact zero_le
    | succ n IH => rw [Function.iterate_succ_apply']; exact (G_normal.monotone IH).trans_eq F
  exact I.not_ge (point_le.trans_eq E)

private theorem omega_lt_G (i : O) : (ω:O)<G i := by
  have Q := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps (G_eps i))
  rwa [opow_one,G_eps i] at Q

theorem exact_theta_along_ordinary_G_below_restart :
    ∀ i : O,G i<point → theta stdΩ 2 0 (poly [ω,0] i)=G i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i IH =>
    intro I
    let l₀ : List O := [ω,0]
    let b := G i
    have E : IsEps b := G_eps i
    have bl : b<Ω := I.trans (point_lt_smallVeblen.trans svo_lt_Ω₁)
    have ib : i<b := i_lt_G_before_fixed I
    have hcoeff : ∀ c∈l₀,c<b := by
      simp only [l₀,List.mem_cons,List.not_mem_nil,or_false]
      rintro c (rfl|rfl)
      · exact omega_lt_G i
      · exact (one_lt_of_eps E).pos
    have hcoeffΩ : ∀ c∈l₀,c<Ω := fun c hc=>(hcoeff c hc).trans bl
    have low : b≤theta stdΩ 2 0 (poly l₀ i) := (G_eq_V i).trans_le
      (V_le_theta_poly hcoeffΩ (ib.trans bl))
    have Ac : poly l₀ i<Ω^ω := poly_lt_opow_omega hcoeffΩ (ib.trans bl)
    have wn : IsNormal (ω^· : O→O) := isNormal_opow one_lt_omega0
    have wp : (0:O)<(ω:O)^(0:O) := by simp
    have b1 := one_lt_of_eps E
    have bp := b1.pos
    have closedPow : ∀ r<b,(ω:O)^r<b := fun r hr=>(wn.strictMono hr).trans_eq E
    have hull : ∀ {u : O}, C stdΩ 2 0 (poly l₀ i) b u → PolyLt b u := by
      refine polyLt_of_hull bp bl.le (principal_of_eps E) closedPow ?_
      intro ξ ξA Ξ
      obtain ⟨l',y',ll,yy,rfl⟩ := Ξ (ξA.trans Ac)
      let m := max l'.length l₀.length
      let p := List.replicate (m-l'.length) 0++l'
      let q := List.replicate (m-l₀.length) 0++l₀
      have len : p.length=q.length := by simp only [p,q,List.length_append,List.length_replicate]; omega
      have PB : ∀ c∈p,c<b := by
        intro c hc
        rcases List.mem_append.1 hc with L|L
        · rw [List.eq_of_mem_replicate L]; exact bp
        · exact ll c L
      have QB : ∀ c∈q,c<Ω := by
        intro c hc
        rcases List.mem_append.1 hc with L|L
        · rw [List.eq_of_mem_replicate L]; exact Ω₁_pos
        · exact hcoeffΩ c L
      have pp : poly p y'=poly l' y' := poly_pad _ _ _
      have qp : poly q i=poly l₀ i := poly_pad _ _ _
      have cmp : poly p y'<poly q i := by rw [pp,qp]; exact ξA
      rcases (poly_lt_iff_lex len (fun c hc=>(PB c hc).trans bl) QB (yy.trans bl) (ib.trans bl)).1 cmp with Lex|⟨Eq,yi⟩
      · have T : b=V (ω^·) q i := (G_eq_V i).trans
          (congrFun (V_pad wn wp (m-l₀.length) l₀).symm i)
        have Vt : V (ω^·) p (y'+1)<b := by
          rw [T]
          exact V_lt_of_lexLt wn wp len Lex (fun c hc=>T ▸ PB c hc)
            (T ▸ ((principal_of_eps E) yy b1))
        have L := theta_poly_le_V_succ (fun c hc=>(PB c hc).trans bl) (yy.trans bl) (Vt.trans bl)
        rw [pp] at L
        exact L.trans_lt Vt
      · have Y := G_normal.strictMono yi
        have ZZ : poly l' y'=poly l₀ y' := by
          rw [←pp,Eq,poly_pad]
        rw [ZZ,IH y' yi (Y.trans I)]
        exact Y
    have H : ∀ z,C stdΩ 2 0 (poly l₀ i) b z→z<Ω→z<b := by
      intro z Z zΩ
      have hz : z<Ω^ω := zΩ.trans (by simpa only [opow_one] using
        ((isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0))
      obtain ⟨l,y,_,Y,rfl⟩ := hull Z hz
      rw [poly_allzero (poly_lt_Ω₁_implies_allzero zΩ)]
      exact Y
    exact (theta_le_of_candidate (by decide) ⟨bl,H,poly_mem_C bp bl.le hcoeff ib⟩).antisymm low

theorem ordinary_G_branch_cycle_limit_wilken {i : O} (I : G i<point) :
    muBase 1 (G i)=(G i)^ω := by
  let b := G i
  let M := baseLadder (.inr (G_eps i))
  have E : IsEps b := G_eps i
  have b1 := one_lt_of_eps E
  have ib : i<b := i_lt_G_before_fixed I
  have bw : b<oneInf stdΩ := I.trans (point_lt_smallVeblen.trans svo_lt_oneInf)
  have hi : baseΩ b 0<oneInf stdΩ := by rwa [baseΩ_zero]
  let d : O := Ω*(Ω*ω)
  have V : theta stdΩ 2 0 (d+i)=b := by
    rw [←arg_polynomial]
    exact exact_theta_along_ordinary_G_below_restart i I
  have Xi : i<Ω := ib.trans (bw.trans (oneInf_lt stdLadder))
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
  change muBase 1 b=b^ω
  rw [muBase,baseΩ_one,muOp,D,Q,lp,iotaT_eq stdLadder M hi J,C,Nat.cast_zero,add_zero,Z,add_zero,
    opow_mul,E]

theorem exact_mu_along_G_below_first_native_restart {R : Rows}
    (hR : presents (·≤2) false R) (i : O) (I : G i<FirstChartBeyondCycle R) :
    muVal R (G i)=muBase 1 (G i) := by
  have H := I.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have E := G_eps i
  have V := G_admits_limit hR i H.le
  have T := DotWilkenBridgeNativeCycleLimitRoom.idx_power E
  change (ω:O)^(G i*ω)=(G i)^ω at T
  have T' : muVal R (G i)≤(ω:O)^(G i*ω) := le_of_not_gt fun L=>
    I.not_ge ((firstChartBeyondCycle_spec hR).2 ⟨H.trans (nativeChainIndex_lt_A 1),E,L⟩)
  have Q : muVal R (G i)=(ω:O)^(G i*ω) := T'.antisymm V
  exact (Q.trans T).trans (ordinary_G_branch_cycle_limit_wilken (I.trans_le (first_native_restart_le_point hR))).symm

#print axioms exact_theta_along_ordinary_G_below_restart
#print axioms ordinary_G_branch_cycle_limit_wilken
#print axioms exact_mu_along_G_below_first_native_restart
end
end LogicUnity.CrossRepo.DotWilkenBridgeBeforeFirstRestartBranch

