import LogicUnity.CrossRepo.DotWilkenBridgeRestartEarlierCap
import LogicUnity.CrossRepo.DotWilkenBridgeRestartCofinalDisagreement

namespace LogicUnity.CrossRepo.DotWilkenBridgeRestartCycleHostClassification
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O)
open DotWilkenBridgeNativeSecondTower (G G_eps G_normal nextCheck_fixed)
open DotWilkenBridgeBeforeFirstRestartBranch
open DotWilkenBridgeRestartCofinalDisagreement
open DotWilkenBridgeSecondTowerTheta (Ω point point_lt_smallVeblen)
open HeightThetaSvo hiding O
open Wilken2021W22Witness
open private d argD_le_anchor from LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
open private earlier_strict_mu_of_argD_lt poly_d_add from LogicUnity.CrossRepo.DotWilkenBridgeRestartEarlierCap
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open Wilken2021W98RecursiveEmptyScopeKappa
noncomputable section
set_option maxHeartbeats 1850000

theorem exact_arithmetic_cycle_host_iff_G {b : O} (E : IsEps b) (B : b<point) :
    muBase 1 b=b^ω ↔ ∃ j < b,G j=b := by
  constructor
  · intro M
    let L := stdLadder
    have I : point < infOp 1 := by
      rw [infOp_one]
      exact point_lt_smallVeblen.trans svo_lt_oneInf
    have bi : b < infOp 1 := B.trans I
    have b1 := one_lt_of_eps E
    have HT : IsTheta0 stdΩ b := by
      simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) b1.le bi
    obtain ⟨D,_,eq⟩ := HT.spec L
    have D0 : argD stdΩ b=d := (argD_le_anchor E B).antisymm (by
      by_contra! U
      exact (earlier_strict_mu_of_argD_lt E B U).ne M)
    let j := argE stdΩ b
    have jb : j < b := argE_lt_self L HT
    have GP : G point=point := nextCheck_fixed
    have GjP : G j<point := (G_normal.strictMono (jb.trans B)).trans_eq GP
    have jΩ : j<Ω := (jb.trans bi).trans (by rw [infOp_one]; exact oneInf_lt L)
    have Co : ∀ c∈([ω,0] : List O),c<Ω := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro c (rfl|rfl)
      · exact omega0_lt_Ω₁
      · exact L.pos 1
    have H : poly [ω,0] j<thetaSup stdΩ 2 1 := by
      have BB := (poly_lt_opow_omega Co jΩ).trans ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
      exact BB.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) L (by decide) 3)
    have A : poly [ω,0] j=arg0 stdΩ b := by
      rw [poly_d_add,←argD_add_argE,D0]
    refine ⟨j,jb,?_⟩
    rw [←exact_theta_along_ordinary_G_below_restart j GjP,←thetaLim_eq L (by decide) H,A,eq]
  · rintro ⟨j,_,rfl⟩
    exact ordinary_G_branch_cycle_limit_wilken B

theorem early_restart_cofinal_off_branch_mu_or_on_branch_kappa {R : Rows}
    (hR : presents (·≤2) false R) (B : FirstChartBeyondCycle R < point) :
    ∀ z<FirstChartBeyondCycle R,∃ a,z<a ∧ a<FirstChartBeyondCycle R ∧
      IsEps a ∧ muVal R a=a^ω ∧
      ((¬∃ j < a,G j=a) ∧ muBase 1 a < muVal R a ∨
        (∃ j < a,G j=a) ∧ fixedOps.kappa [] (a+1)<kappaVal R (a+1)) := by
  intro z Z
  obtain ⟨a,za,ab,E,M,H⟩ := hypothetical_early_restart_has_cofinal_disagreement hR B z Z
  have aP := ab.trans B
  have F := exact_arithmetic_cycle_host_iff_G E aP
  refine ⟨a,za,ab,E,M,?_⟩
  by_cases G' : ∃ j < a,G j=a
  · exact .inr ⟨G',H.resolve_left (by rw [M,F.mpr G']; exact lt_irrefl _)⟩
  · exact .inl ⟨G',M ▸ (DotWilkenBridgeFirstRestartUpper.earlier_arithmetic_does_not_restart E aP).lt_of_ne
      (fun q=>G' (F.mp q))⟩

#print axioms exact_arithmetic_cycle_host_iff_G
#print axioms early_restart_cofinal_off_branch_mu_or_on_branch_kappa
end
end LogicUnity.CrossRepo.DotWilkenBridgeRestartCycleHostClassification
