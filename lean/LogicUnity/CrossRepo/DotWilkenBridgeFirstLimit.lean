import LogicUnity.CrossRepo.DotWilkenBridgeNativeMu
import LogicUnity.CrossRepo.Wilken2021W59ExactEpsilonOmegaComponent
import LogicUnity.CrossRepo.DotSecondEpsilonExactMu
import LogicUnity.CrossRepo.HeightThetaGammaZero

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstLimit
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRow2Recurrence
open RelativeEdgeStops RelativeKappaWallRecurrence RelativeChartHypBounded RelativeRowTwoSkeleton
open HeightStopsTerminalCaps
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local)
open DotWilkenHeight
open DotWilkenBridgeNativeMu
open DotSecondEpsilonExactMu (rel_second_index_le_quotient secondEps_ordinal_comparison)
open Wilken2021

theorem epsOmega_native_kappa {R : Rows} (hR : presents (·≤2) false R) :
    (ε_ ω : O) < A ∧ kappaVal R (ε_ ω) = ε_ ω := by
  have g := gamma0_le_firstNativeHighBase_lt_firstChartBeyondCycle hR
  have ee : (ε_ ω : O) < Γ₀ :=
    veblen_lt_gamma0_of_lt (one_lt_omega0.trans omega0_lt_gamma0_local) omega0_lt_gamma0_local
  have le := (ee.le.trans g.1).trans g.2.le
  exact ⟨le.trans_lt (firstChartBeyondCycle_spec hR).1.1,
    (native_epsilon_fixed_through_firstChartBeyondCycle hR le (omega0_opow_epsilon _)).2.1⟩

theorem epsOmega_native_wall {R : Rows} (hR : presents (·≤2) false R) :
    lhVal (ε_ ω : O) = ε_ ω*(ω+1)+1 := by
  let e : O := ε_ ω
  obtain ⟨aA,kap⟩ := epsOmega_native_kappa hR
  have hW := (kappaVal_spec hR aA).2.1
  rw [kap] at hW
  have H := (Wilken2021W59ExactEpsilonOmegaComponent.exact_last_reaches hR).1
  have hL : RnKappaIndex.IsLh (R 1) e (e*(ω+1)+1) := by
    change IsGreatest {z | R 1 e z} (e*(ω+1)+1)
    simp only [mul_add_one]
    refine ⟨(H _).2 ⟨?_,le_rfl⟩,fun z hz=>(H z).1 hz |>.2⟩
    exact (Ordinal.le_mul_left e omega0_pos).trans (le_self_add.trans le_self_add)
  exact hW.unique hL

theorem epsOmega_native_mu {R : Rows} (hR : presents (·≤2) false R) :
    muVal R (ε_ ω : O) = ω := by
  let e : O := ε_ ω
  obtain ⟨aA, kap⟩ := epsOmega_native_kappa hR
  have ep : (ω:O)^e=e := omega0_opow_epsilon _
  have e0 : 0<e := epsilon_pos _
  have wr : lhVal e < e*(ω:O)^2 := by
    rw [epsOmega_native_wall hR]
    apply lt_of_le_of_lt _ (secondEps_ordinal_comparison e0)
    apply add_le_add_right
    exact Order.one_le_iff_pos.2 (mul_pos e0 (omega0_pos.trans (lt_add_one ω)))
  have rp : (1 : O)*ω^e=e := by rw [one_mul,ep]
  have BL := blockLaws_of_exceptional addIndec_one rp (boundedExceptions_one hR aA)
  have κ : relKappa 1 e=e := (relKappa_one_eq hR aA).trans kap
  rw [relLh_one_eq hR aA,κ] at BL
  let μ := relMuVal 1 e (lhVal e)
  have μnative : μ = muVal R e := by
    have H := relMu_one_eq hR (show e < A from aA)
    rw [relLh_one_eq hR (show e < A from aA),κ] at H
    exact H
  have muBound : μ < (ω:O)^2 := by
    by_contra! h
    have Hν := RelativeRowTwoSkeleton.nuVal_mem_nuSet zero_lt_one BL (show μ≤μ from le_rfl)
    obtain ⟨q,Q⟩ := Hν.2.1
    have ht := rel_second_index_le_quotient zero_lt_one BL μ le_rfl
    rw [Q,Ordinal.mul_div_cancel _ e0.ne'] at ht
    have lo : e*(ω:O)^2 ≤ relNuVal 1 e (lhVal e) μ :=
      (mul_le_mul_right (h.trans ht) e).trans_eq Q.symm
    exact wr.not_ge (lo.trans Hν.1.2)
  have hi : muVal R e < (ω:O)^2 := μnative ▸ muBound
  have low := omega0_le_muVal hR aA ep
  obtain ⟨z,zp,zmu⟩ := muVal_exists_opow hR aA ep
  have zl : (1:O)≤z := by
    by_contra! lt
    exact low.not_gt (zmu.trans_lt (((opow_lt_opow_iff_right one_lt_omega0).2 lt).trans_eq (opow_one ω)))
  have zu : z<(1:O)+1 := (opow_lt_opow_iff_right one_lt_omega0).1 (by
    rw [opow_add_one,opow_one,←pow_two]
    exact zmu ▸ hi)
  rw [zmu,(Order.lt_add_one_iff.1 zu).antisymm zl,opow_one]

theorem pureMuBridge_epsOmega {R : Rows} (hR : presents (·≤2) false R) :
    muVal R (ε_ ω : O) = muBase 1 (ε_ ω) :=
  (epsOmega_native_mu hR).trans (Wilken2021W28FirstEpsilonBand.mu_band ω le_rfl).symm

#print axioms epsOmega_native_kappa
#print axioms epsOmega_native_wall
#print axioms epsOmega_native_mu
#print axioms pureMuBridge_epsOmega
end LogicUnity.CrossRepo.DotWilkenBridgeFirstLimit
