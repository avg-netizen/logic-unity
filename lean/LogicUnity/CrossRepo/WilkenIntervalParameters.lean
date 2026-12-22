import LogicUnity.CrossRepo.WilkenIntervalBinaryRepair

/-!
# Both repaired parameters at arbitrary finite arity and a proper final operand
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

open private omega_dvd_Omega mod_add_of_omega_dvd limPart_add_of_omega_dvd limPart_le
  limPart_eq_zero_of_lt_omega limPart_pos_of_omega_le from
  LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu

/-- Evaluation of the leading argument alone. This is the arithmetic
step of finite_arity_veblen_wilken_mu after separating the operand. -/
theorem mu_of_poly {a d : O} (E : IsEps a) (hlt : a < oneInf stdΩ)
    (hd0 : 0 < d) (rest : List O) (η : O)
    (hcoeff : ∀ x ∈ d :: rest, x < a) (hη : η < a)
    (harg : argD stdΩ a = poly ((d :: rest) ++ [η]) 0) :
    ∃ c : O, lastNonzero (d :: rest) = some c ∧
      muBase 1 a =
        (ω:O) ^ (polyAt a (d :: rest) (limPart η)
          + ((if η < ω ∧ ¬ Order.IsSuccLimit c then (1 : ℕ) else 0) : O) + η % ω) := by
  have hdiv : argD stdΩ a / Ω = poly (d :: rest) η := by
    rw [harg, poly_append_singleton_div_Omega]
  have hω_dvd_poly0 : (ω:O) ∣ poly (d :: rest) 0 := by
    rw [← polyAt_Omega]
    exact omega_dvd_Omega.trans (polyAt_zero_dvd Ω (d :: rest))
  have hpoly_split : poly (d :: rest) η = poly (d :: rest) 0 + η := by
    rw [← polyAt_Omega, polyAt_add_tail, polyAt_Omega]
  have hmod : (argD stdΩ a / Ω) % ω = η % ω := by
    rw [hdiv, hpoly_split, mod_add_of_omega_dvd hω_dvd_poly0]
  have hlim : limPart (argD stdΩ a / Ω) = poly (d :: rest) (limPart η) := by
    rw [hdiv, hpoly_split, limPart_add_of_omega_dvd hω_dvd_poly0,
      ← polyAt_Omega, ← polyAt_add_tail, polyAt_Omega]
  have hlim_lt : limPart η < a := (limPart_le η).trans_lt hη
  have hIT : ∃ n, IT stdΩ (baseΩ a) n (poly (d :: rest) (limPart η))
      (polyAt a (d :: rest) (limPart η)) :=
    IT_poly E hlt hd0 rest hcoeff hlim_lt
  have hiota : iotaT stdΩ (baseΩ a) (limPart (argD stdΩ a / Ω)) =
      polyAt a (d :: rest) (limPart η) := by
    obtain ⟨n, hn⟩ := hIT
    rw [hlim]
    exact iotaT_eq stdLadder (baseLadder (.inr E)) hlt hn
  obtain ⟨c, hc_last, _, _⟩ := lastNonzero_eq_some_of_head_pos hd0 rest
  have hchi : chi (baseΩ a) (polyAt a (d :: rest) (limPart η)) =
      if η < ω ∧ ¬ Order.IsSuccLimit c then 1 else 0 := by
    by_cases hηω : η < ω
    · have hlim0 : limPart η = 0 := limPart_eq_zero_of_lt_omega hηω
      rw [hlim0, chi_polyAt_zero E hlt hc_last hcoeff]
      by_cases hlimc : Order.IsSuccLimit c
      · simp [hηω, hlimc]
      · simp [hηω, hlimc]
    · have hlimpos : 0 < limPart η := limPart_pos_of_omega_le (not_lt.1 hηω)
      rw [chi_polyAt_pos E (d :: rest) hlimpos hlim_lt]
      simp [hηω]
  have hmu : muBase 1 a =
      (ω:O) ^ (polyAt a (d :: rest) (limPart η)
        + ((if η < ω ∧ ¬ Order.IsSuccLimit c then (1 : ℕ) else 0) : O)
        + η % ω) := by
    unfold muBase
    rw [baseΩ_one, muOp]
    change (ω:O) ^ (iotaT stdΩ (baseΩ a) (limPart (argD stdΩ a / Ω))
      + ↑(chi (baseΩ a) (iotaT stdΩ (baseΩ a) (limPart (argD stdΩ a / Ω))))
      + (argD stdΩ a / Ω) % ω) = _
    rw [hiota, hchi, hmod]
    split_ifs <;> simp
  exact ⟨c,hc_last,hmu⟩

theorem lambda_of_poly {a d : O} (E : IsEps a) (hlt : a < oneInf stdΩ)
    (hd : 0 < d) (rest : List O) (hcoeff : ∀ x ∈ d :: rest, x < a)
    (D : argD stdΩ a = poly (d :: rest) 0) :
    lambdaOp stdΩ (baseΩ a) a = polyAt a (d :: rest) 0 + zetaDeg stdΩ a := by
  have nz : argD stdΩ a ≠ 0 := by
    rw [D,poly_cons]
    exact ((mul_pos (opow_pos _ (stdLadder.pos 1)) hd).trans_le le_self_add).ne'
  have p := (one_lt_of_eps E).pos
  obtain ⟨n,J⟩ := IT_poly E hlt hd rest hcoeff p
  have T := iotaT_eq stdLadder (baseLadder (.inr E)) hlt J
  have G := lemma_3_14a stdLadder (baseLadder (.inr E)) (baseΩ_zero a) (primary_theta E hlt) nz
  rw [G.2,← G.1,D,T]

theorem finite_parameters {d : O} (hd : 0 < d) (rest : List O) (η t : O)
    (H : value ((d::rest) ++ [η]) t < oneInf stdΩ)
    (B : ∀ c ∈ d :: rest, c < value ((d::rest) ++ [η]) t)
    (U : η < value ((d::rest) ++ [η]) t)
    (P : t < value ((d::rest) ++ [η]) t) :
    let a := value ((d::rest) ++ [η]) t
    (∃ c : O, lastNonzero (d::rest) = some c ∧
      muBase 1 a = (ω:O) ^ (polyAt a (d::rest) (limPart η)
        + ((if η < ω ∧ ¬ IsSuccLimit c then (1 : ℕ) else 0) : O) + η % ω)) ∧
    lambdaOp stdΩ (baseΩ a) a = polyAt a ((d::rest) ++ [η]) 0 + logend t := by
  have E : ∀ x, IsEps (value ((d::rest) ++ [η]) x) := fun x =>
    base_fixes (isNormal_opow one_lt_omega0) (by simp) hd (rest ++ [η]) x
  have I : ∀ c ∈ (d::rest) ++ [η], c < value ((d::rest) ++ [η]) t := by
    intro c m
    rcases List.mem_append.1 m with L|L
    · exact B c L
    rw [List.mem_singleton.1 L]
    exact U
  obtain ⟨D,Z⟩ := argument_poly E (H.trans (oneInf_lt stdLadder)) I P
  refine ⟨mu_of_poly (E t) H hd rest η B U D,?_⟩
  rw [← Z]
  exact lambda_of_poly (E t) H hd (rest ++ [η]) I D

#print axioms mu_of_poly
#print axioms lambda_of_poly
#print axioms finite_parameters

end
end LogicUnity.CrossRepo.WilkenInterval
