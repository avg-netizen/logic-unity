import LogicUnity.CrossRepo.Wilken2021W72FirstBandLambda
import LogicUnity.CrossRepo.DotWilkenBridgeRestartEarlierCap
import LogicUnity.CrossRepo.DotWilkenBridgeNativeResidualUsesEarlierWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryLogEnd
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O)
open DotWilkenBridgeNativeSecondTower (G G_eps G_normal)
open DotWilkenBridgeBeforeFirstRestartBranch
open DotWilkenBridgeSecondTowerTheta (Ω point point_lt_smallVeblen)
open HeightThetaSvo hiding O
open Wilken2021W22Witness
open Wilken2021W43CanonicalLambda (epsilon_delta_ne_zero)
open private d d_expr iota_d_shift from LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
open private poly_d_add from LogicUnity.CrossRepo.DotWilkenBridgeRestartEarlierCap
open private i_lt_G_before_fixed from LogicUnity.CrossRepo.DotWilkenBridgeBeforeFirstRestartBranch
noncomputable section
set_option maxHeartbeats 2600000

private theorem arg_at_G {i : O} (I : G i<point) :
    thetaLim stdΩ 0 (d+i)=G i ∧ argD stdΩ (G i)=d ∧ argE stdΩ (G i)=i := by
  have Xi : i<Ω := (i_lt_G_before_fixed I).trans
    ((I.trans (point_lt_smallVeblen.trans svo_lt_oneInf)).trans (oneInf_lt stdLadder))
  have T : d+i<Ω^Ω := by
    rw [←poly_d_add]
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
  have S : thetaLim stdΩ 0 (d+i)=G i := by
    rw [thetaLim_eq stdLadder (by decide) Td,←poly_d_add,exact_theta_along_ordinary_G_below_restart i I]
  have D : Ω∣d := by change Ω∣Ω*(Ω*ω); exact dvd_mul_right _ _
  refine ⟨S,?_,?_⟩
  · rw [←S]; exact theta0_argD stdLadder Dd D Xi
  · rw [←S,argE,arg0_thetaLim stdLadder Dd]
    exact (lvl_split0 stdLadder D Xi).2

theorem ordinary_G_zeta_is_logend {i : O} (I : G i<point) :
    zetaDeg stdΩ (G i)=logend i := by
  obtain ⟨_,D,A⟩ := arg_at_G I
  change (if IsSupPt stdΩ (argD stdΩ (G i)) (argE stdΩ (G i)) then 0 else
    logend (argE stdΩ (G i)))=logend i
  rw [D,A]
  by_cases Z : i=0
  · rw [Z]
    have S : IsSupPt stdΩ d 0 := fun _ H=>False.elim (not_lt_zero H)
    rw [if_pos S]
    exact (Wilken2021W72FirstBandLambda.logend_zero_iff_zero_or_succ 0).2 (.inl rfl) |>.symm
  have NS : ¬IsSupPt stdΩ d i := by
    intro S
    have V (j : O) (J : j < i) : G j ≤ i := by
      have L := (G_normal.strictMono J).trans I
      exact (arg_at_G L).1.symm.trans_le (S j J)
    rcases Ordinal.zero_or_succ_or_isSuccLimit i with h|⟨j,rfl⟩|H
    · exact Z h
    · have L := (G_normal.strictMono (Order.lt_succ j)).trans I
      have J : IsSuccLimit (G j) :=
        (G_eps j) ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (one_lt_of_eps (G_eps j)).pos
      have U := J.add_one_lt (i_lt_G_before_fixed L)
      rw [←Order.succ_eq_add_one] at U
      exact U.not_ge (V j (Order.lt_succ j))
    · have N := i_lt_G_before_fixed I
      apply N.not_ge
      rw [G_normal.apply_of_isSuccLimit H]
      exact Ordinal.iSup_le fun j=>V j.val j.property
  exact if_neg NS

theorem ordinary_G_lambda_exact_logend {i : O} (I : G i<point) :
    lambdaOp stdΩ (baseΩ (G i)) (G i)=G i*(G i*ω)+logend i := by
  let b := G i
  let L := stdLadder
  let M := baseLadder (.inr (G_eps i))
  have b1 := one_lt_of_eps (G_eps i)
  have bw : b<oneInf stdΩ := I.trans (point_lt_smallVeblen.trans svo_lt_oneInf)
  have bi : b < infOp 1 := by rwa [infOp_one]
  have hi : baseΩ b 0<oneInf stdΩ := by rwa [baseΩ_zero]
  have θ0 := evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ (G_eps i)) b1.le bi
  have θ : IsTheta0 stdΩ b := by simpa only [baseΩ_one] using θ0
  have nz := epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) (G_eps i) b1 θ0
  rw [baseΩ_one] at nz
  obtain ⟨_,D,_⟩ := arg_at_G I
  have F := lemma_3_14a L M (baseΩ_zero b) θ nz
  obtain ⟨n,U⟩ := iota_d_shift (G_eps i) bw
  change lambdaOp stdΩ (baseΩ b) b=b*(b*ω)+logend i
  rw [F.2,←F.1,show argD stdΩ b=d from D,iotaT_eq L M hi U,ordinary_G_zeta_is_logend I]

#print axioms ordinary_G_zeta_is_logend
#print axioms ordinary_G_lambda_exact_logend
end
end LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryLogEnd
