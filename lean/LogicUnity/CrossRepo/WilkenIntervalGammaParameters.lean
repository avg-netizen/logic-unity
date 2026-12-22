import LogicUnity.CrossRepo.WilkenIntervalParameters

/-!
# Repaired caps and arguments in the Veblen hierarchy over Γ
-/

namespace LogicUnity.CrossRepo.WilkenInterval

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightThetaSvo hiding O
open FiniteArityVeblen (Sec V LexLt V_pad V_normal V_pos V_single base_fixes coord_le)
open HeightStopsTernaryVeblen Wilken2021W22Witness
open WilkenBridgeFiniteArityVeblenMu
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenLocation (ExactWall Agreement)
open DotWilkenHeight (towerID)

noncomputable section
set_option maxHeartbeats 1700000
open DotWilkenBridgeEpsilonGridIdentity (eps_first_sector_bho_inf)
open WilkenBridgeBelowBHOPriorElimination (below_BHO_small_exp_global_wall)

open RnTernaryVeblen (sec_one_eq_gamma sec)
open private limPart_eq_zero_of_lt_omega from LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu

abbrev gammaV (η : O) := veblenWith Ordinal.gamma η

theorem gammaV_value (η i : O) : gammaV η i = value [1,η] i := by
  rw [gammaV,← sec_one_eq_gamma,sec,Nat.cast_one]
  rfl

theorem gammaV_eps (η i : O) : IsEps (gammaV η i) := by
  rw [gammaV_value]
  exact base_fixes (isNormal_opow one_lt_omega0) (by simp) one_pos [η] i

theorem gammaV_parameters {η i : O} (s : gammaV η i ≤ towerID 1)
    (u : η < gammaV η i) (p : i < gammaV η i) :
    let a := gammaV η i
    muBase 1 a = a * (ω : O)^(1+η) ∧
    lambdaOp stdΩ (baseΩ a) a = a * (a+η) + logend i := by
  let a := gammaV η i
  have E := gammaV_eps η i
  have L := one_lt_of_eps E
  have H : a < oneInf stdΩ := by
    simpa only [infOp,baseΩ_one] using eps_first_sector_bho_inf s
  have T := finite_parameters (d:=1) one_pos [] η i
  simp only [List.cons_append,List.nil_append,← gammaV_value] at T
  obtain ⟨⟨c,C,M⟩,Z⟩ := T H (by simpa only [List.mem_singleton,forall_eq] using L) u p
  have e : c = 1 := by simpa [lastNonzero] using C.symm
  have N : ¬ IsSuccLimit (1 : O) := fun g =>
    one_lt_omega0.not_ge (omega0_le_of_isSuccLimit g)
  subst c
  refine ⟨?_,?_⟩
  · have F (y : O) : polyAt a [1] y = a + y := by simp [polyAt]
    change muBase 1 a = (ω:O)^(polyAt a [1] (limPart η) +
      ((if η < ω ∧ ¬ IsSuccLimit (1:O) then (1:ℕ) else 0) : O) + η%ω) at M
    rw [F] at M
    change muBase 1 a = a * (ω : O)^(1+η)
    have ea : (ω : O)^a = a := E
    by_cases h : η < ω
    · rw [if_pos ⟨h,N⟩,limPart_eq_zero_of_lt_omega h,add_zero,Nat.cast_one,
        Ordinal.mod_eq_of_lt h,add_assoc,opow_add,ea] at M
      exact M
    rw [if_neg (fun g => h g.1),add_zero,add_assoc,limPart_add_mod,
      opow_add,ea] at M
    rwa [one_add_of_omega0_le (not_lt.1 h)]
  · have F : polyAt a [1,η] 0 = a * (a+η) := by
      simp [polyAt,opow_add_one,mul_add]
    change lambdaOp stdΩ (baseΩ a) a = polyAt a [1,η] 0 + logend i at Z
    rw [F] at Z
    exact Z

#print axioms gammaV_value
#print axioms gammaV_eps
#print axioms gammaV_parameters

end
end LogicUnity.CrossRepo.WilkenInterval
