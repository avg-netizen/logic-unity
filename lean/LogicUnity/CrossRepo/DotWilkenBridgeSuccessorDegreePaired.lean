import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleFromFiniteCarry
import LogicUnity.CrossRepo.DotWilkenBridgeFullCommonNu

namespace LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreePaired
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open RnTernaryVeblen (tveb tveb_eq_V sec sec_succ_eq sec_normal sec_pos
  sec_lt_phiOmega00 phiOmega00 phiOmega00_le_valueIndex_chain2 omega0_opow_tveb)
open DotWilkenBridgeSuccessorDegreeReverse DotWilkenBridgeTernaryCutoffExact
open DotWilkenBridgePolyDerivative (positive_section_epsilon)
open DotWilkenBridgeNativeCycleFromFiniteCarry
open DotWilkenBridgeEpsilonGridIdentity
open LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu (ternary_veblen_wilken_mu_succ_finite)
open Wilken2021W98RecursiveEmptyScopeKappa
noncomputable section
set_option maxHeartbeats 1750000

theorem finite_ternary_vessel_lt_tau (n k : ℕ) :
    tveb (n+1) (k:O) 0<phiOmega00 := by
  let b := sec (n+2) 0
  have B : IsEps b := positive_section_epsilon (n+1) 0
  have N := isNormal_veblenWith_zero (sec_normal (n+1)) (sec_pos (n+1))
  have F : tveb (n+1) b 0=b := by
    change tveb (n+1) (sec (n+2) 0) 0=sec (n+2) 0
    rw [sec_succ_eq]
    exact deriv_fp N 0
  exact ((N.strictMono ((natCast_lt_omega0 k).trans_le (omega0_le_of_opow_self B))).trans_eq F).trans
    (sec_lt_phiOmega00 (n+2))

theorem finite_successor_level_wilken_mu (n k : ℕ) :
    let a := tveb (n+1) (k:O) 0
    muBase 1 a=(ω:O)^(a*((n+1:ℕ):O)+((k+1:ℕ):O)) := by
  let a := tveb (n+1) (k:O) 0
  let d : O := ((n+1:ℕ):O)
  have E : IsEps a := omega0_opow_tveb (n+1) (Or.inl (Nat.succ_pos n)) 0
  have B : a≤towerID 1 := (finite_ternary_vessel_lt_tau n k).le.trans
    DotWilkenBridgePaperEnumeration.ternary_limit_lt_BHO.le
  have H : a<oneInf stdΩ := by
    have I := eps_first_sector_bho_inf B
    rwa [infOp_one] at I
  have Dp : 0<d := by change (0:O)<((n+1:ℕ):O); exact_mod_cast Nat.succ_pos n
  have DS : ¬ IsSuccLimit d := by
    change ¬ IsSuccLimit ((n+1:ℕ):O)
    rw [Nat.cast_succ,←Order.succ_eq_add_one]
    exact not_isSuccLimit_succ (n:O)
  have N := omega0_le_of_opow_self E
  have V : a=FiniteArityVeblen.V (ω ^ ·) [d,(k:O)] 0 :=
    tveb_eq_V (n+1) _ _
  have C := ternary_veblen_wilken_mu_succ_finite Dp DS (natCast_lt_omega0 k)
    (V ▸ H) (V ▸ ((natCast_lt_omega0 (n+1)).trans_le N))
    (V ▸ ((natCast_lt_omega0 k).trans_le N))
  change muBase 1 a=_
  rw [Nat.cast_succ,opow_add,opow_mul,E]
  exact V.symm ▸ C

theorem finite_successor_level_native_wilken_kappa_mu_nu {R : Rows}
    (hR : presents (·≤2) false R) (n k : ℕ) :
    let a := tveb (n+1) (k:O) 0
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      ∀ ξ≤muVal R a,nuVal R a ξ=fixedOps.nu [a] ξ := by
  let a := tveb (n+1) (k:O) 0
  have L := finite_ternary_vessel_lt_tau n k
  have B := L.le.trans DotWilkenBridgePaperEnumeration.ternary_limit_lt_BHO.le
  have H := L.trans_le phiOmega00_le_valueIndex_chain2
  have E : IsEps a := omega0_opow_tveb (n+1) (Or.inl (Nat.succ_pos n)) 0
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR H.le E
  have M := (finite_successor_level_exact_native_mu hR n k).trans
    (finite_successor_level_wilken_mu n k).symm
  exact ⟨K.trans (first_sector_epsilon_grid_identity E B).symm,M,fun i I=>
    DotWilkenBridgeFullCommonNu.native_repaired_nu_entire_common_domain hR
      (H.trans (nativeChainIndex_lt_A 1)) E B K i I (I.trans_eq M)⟩

/-- Explicitly reconciles the recent raw finite-carry/one-edge reports
with the already-filed native cutoffs; no second limit can occur here. -/
theorem earlier_cycle_cutoffs_reconcile {R : Rows} (hR : presents (·≤2) false R) :
    (∀ n,finiteCarryBase R n=sec (n+1) 0) ∧ firstNativeCycle R=phiOmega00 := by
  have F (n : ℕ) := finite_fan_hosts_exact_sections hR (finite_carry_base_has_fan hR n)
  refine ⟨F,?_⟩
  rw [first_native_cycle_is_sup_finite_carry_bases hR,funext F,sup_positive_sections_exact]

#print axioms finite_successor_level_wilken_mu
#print axioms finite_successor_level_native_wilken_kappa_mu_nu
#print axioms earlier_cycle_cutoffs_reconcile
end
end LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreePaired
