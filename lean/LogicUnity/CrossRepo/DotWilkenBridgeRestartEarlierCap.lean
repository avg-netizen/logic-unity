import LogicUnity.CrossRepo.DotWilkenBridgeBeforeFirstRestartBranch
import LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
import LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed

namespace LogicUnity.CrossRepo.DotWilkenBridgeRestartEarlierCap
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O)
open DotWilkenBridgeNativeSecondTower (G G_eps G_normal)
open DotWilkenBridgeBeforeFirstRestartBranch
open DotWilkenBridgeSecondTowerTheta (Ω point point_lt_smallVeblen)
open HeightThetaSvo hiding O
open Wilken2021W22Witness
open private d d_expr argD_le_anchor iota_d_shift from LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
noncomputable section
set_option maxHeartbeats 2050000

private theorem d_closed : UpperClosed stdΩ 0 d := by
  rw [←d_expr]
  exact .theta (by decide)
    ((stdLadder.add_one_lt (stdLadder.lt_succ 1)).trans (Omega_lt_thetaLimSup stdLadder 1))
    (.sum (UpperClosed.omega stdLadder (m:=0) (k:=1) (by decide)) (.small le_rfl))

private theorem poly_d_add (i : O) : poly [ω,0] i=d+i := by
  change poly [ω,0] i=Ω*(Ω*ω)+i
  simp [poly_cons,poly_allzero,opow_one,mul_assoc]

/-- The earlier target may be any ordinary G-index whose remainder
is below the input epsilon, not only a fixed finite anchor. -/
theorem arg0_below_ordinary_branch_cap {b i : O} (E : IsEps b) (ib : i<b)
    (B : b<G i) (G' : G i<point) : arg0 stdΩ b<d+i := by
  let L := stdLadder
  have I : point < infOp 1 := by
    rw [infOp_one]
    exact point_lt_smallVeblen.trans svo_lt_oneInf
  have bi : b < infOp 1 := B.trans (G'.trans I)
  have iΩ : i<Ω := (ib.trans bi).trans (by rw [infOp_one]; exact oneInf_lt L)
  have Co : ∀ c∈([ω,0] : List O),c<Ω := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact omega0_lt_Ω₁
    · exact L.pos 1
  have H : d+i<thetaSup stdΩ 2 1 := by
    rw [←poly_d_add]
    have BB := (poly_lt_opow_omega Co iΩ).trans ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
    exact BB.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) L (by decide) 3)
  have H' : d+i<thetaLimSup stdΩ 1 := H.trans_le
    (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have V : thetaLim stdΩ 0 (d+i)=G i := by
    rw [thetaLim_eq L (by decide) H,←poly_d_add,exact_theta_along_ordinary_G_below_restart i G']
  have b1 := one_lt_of_eps E
  have HT : IsTheta0 stdΩ b := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) b1.le bi
  obtain ⟨D,_,eq⟩ := HT.spec L
  have T := TLim_mono L (d_closed.tlimZero L) 1 (by decide)
  have Ds := UpperClosed.star_le L d_closed T
  have S := starLim_add_low L T iΩ
  have A : starLim stdΩ 0 (d+i)<b := S.trans_lt ((max_le_max Ds le_rfl).trans_lt (max_lt b1 ib))
  have F := (thetaLim_lt_thetaLim_iff L D H').1 (eq.trans_lt (B.trans_eq V.symm))
  exact (F.resolve_right (fun O=>A.not_ge (eq.symm.trans_le O))).1

private theorem earlier_strict_mu_of_argD_lt {b : O} (E : IsEps b) (B : b<point)
    (D : argD stdΩ b<d) : muBase 1 b<b^ω := by
  let L := stdLadder
  let M := baseLadder (.inr E)
  have bw : b<oneInf stdΩ := B.trans (point_lt_smallVeblen.trans svo_lt_oneInf)
  have I : baseΩ b 0<oneInf stdΩ := by rwa [baseΩ_zero]
  have bI : b < infOp 1 := by rwa [infOp_one]
  have b1 := one_lt_of_eps E
  have θ : IsTheta0 stdΩ b := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) b1.le bI
  have nz := Wilken2021W43CanonicalLambda.epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) E b1
    (by simpa only [baseΩ_one] using θ)
  rw [baseΩ_one] at nz
  obtain ⟨n,T⟩ := iota_d_shift E bw
  have lo : stdΩ 0≤baseΩ b 0 := by rw [stdΩ_zero,baseΩ_zero]; exact b1.le
  have tr : TRestr stdΩ (baseΩ b 0) (argD stdΩ b) := by
    simpa only [baseΩ_zero] using argD_mem_TRestr L θ
  have J := (iotaT_lt_iff L M I lo tr (T.tsub L M I)).2 D
  rw [iotaT_eq L M I T] at J
  obtain ⟨x,k,_,_,F,G⟩ := mu_normal L M (baseΩ_zero b) θ nz
  rw [F] at J
  have F' : x+(k:O)<b*ω := (mul_lt_mul_iff_right₀ b1.pos).1 J
  have W : IsSuccLimit (b*ω) := isSuccLimit_mul_left
    (E ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow b1.pos) omega0_pos
  have J' : x+((k+chi (baseΩ b) x:ℕ):O)<b*ω := by
    rw [Nat.cast_add,←add_assoc]
    have C : (↑(chi (baseΩ b) x):O)≤1 := by exact_mod_cast chi_le_one (Ω:=baseΩ b) x
    exact (add_le_add_right C _).trans_lt (W.add_one_lt F')
  rw [muBase,baseΩ_one,G,←show (ω:O)^(b*ω)=b^ω by rw [opow_mul,E]]
  exact (isNormal_opow one_lt_omega0).strictMono J'

theorem earlier_lambda_has_bounded_tail {b i : O} (E : IsEps b) (ib : i<b)
    (B : b<G i) (G' : G i<point) (Q : muBase 1 b=b^ω) :
    ∃ z < i,lambdaOp stdΩ (baseΩ b) b=b*(b*ω)+z := by
  let L := stdLadder
  let M := baseLadder (.inr E)
  have bp := B.trans G'
  have bw : b<oneInf stdΩ := bp.trans (point_lt_smallVeblen.trans svo_lt_oneInf)
  have I : baseΩ b 0<oneInf stdΩ := by rwa [baseΩ_zero]
  have bI : b < infOp 1 := by rwa [infOp_one]
  have b1 := one_lt_of_eps E
  have θ : IsTheta0 stdΩ b := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) b1.le bI
  have nz := Wilken2021W43CanonicalLambda.epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) E b1
    (by simpa only [baseΩ_one] using θ)
  rw [baseΩ_one] at nz
  have D : argD stdΩ b=d := (argD_le_anchor E bp).antisymm (by
    by_contra! U
    exact (earlier_strict_mu_of_argD_lt E bp U).ne Q)
  have Z : argE stdΩ b < i := (add_lt_add_iff_left d).1 (by
    have F := argD_add_argE (Ω:=stdΩ) b
    rw [D] at F
    exact F.le.trans_lt (arg0_below_ordinary_branch_cap E ib B G'))
  have F := lemma_3_14a L M (baseΩ_zero b) θ nz
  obtain ⟨n,T⟩ := iota_d_shift E bw
  refine ⟨zetaDeg stdΩ b,(zetaDeg_le_argE b).trans_lt Z,?_⟩
  rw [F.2,←F.1,D,iotaT_eq L M I T]

#print axioms arg0_below_ordinary_branch_cap
#print axioms earlier_lambda_has_bounded_tail
end
end LogicUnity.CrossRepo.DotWilkenBridgeRestartEarlierCap

