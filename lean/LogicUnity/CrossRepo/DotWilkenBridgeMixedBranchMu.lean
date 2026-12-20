import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchArgument

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchMu
open Ordinal Order Wilken2021 OriginalProblems.Patterns
open scoped Classical Ordinal
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open Wilken2021W22Witness
open HeightThetaSvo hiding O
open DotWilkenBridgeSecondTowerTheta (Ω)
open DotWilkenBridgeMixedBranchArgument
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeMixedRoomCopy
open DotWilkenBridgeWeakDiagonalSolved DotWilkenBridgeWeakDiagonalConsequences
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero)
open private omega_dvd_Omega limPart_add_of_omega_dvd mod_add_of_omega_dvd chi_a_mul_omega IT_Omega_mul_omega from
  LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 4800000

theorem mixed_cut_chi_zero {a δ : O} (E : IsEps a) (D : δ<a) :
    chi (baseΩ a) (a*ω+limPart δ)=0 := by
  let M := baseLadder (.inr E)
  have lim_lt := (le_self_add.trans_eq (limPart_add_mod δ)).trans_lt D
  by_cases Z : limPart δ=0
  · rw [Z,add_zero]; exact chi_a_mul_omega E
  · rw [chi_add M _ Z]
    exact chi_of_lt (by simpa only [baseΩ_zero] using lim_lt)

theorem repaired_mu_of_mixed_branch_argument {a δ : O} (E : IsEps a) (D : δ<a)
    (AI : a<oneInf stdΩ) (A : argD stdΩ a=phaseArg δ) :
    muBase 1 a=mixedIndex a δ := by
  let L := stdLadder
  let M := baseLadder (.inr E)
  have L0 : baseΩ a 0<oneInf stdΩ := by rwa [baseΩ_zero]
  have aΩ := AI.trans (oneInf_lt L)
  have l := (le_self_add.trans_eq (limPart_add_mod δ)).trans_lt D
  have T : ∃ n,IT stdΩ (baseΩ a) n (Ω*ω+limPart δ) (a*ω+limPart δ) := by
    refine WilkenBridgeSecondTowerMuExact.IT_add_lt_base (limPart δ) ?_
      (mul_pos (L.pos 1) omega0_pos).ne' ?_ (IT_Omega_mul_omega E) l
    · exact aΩ.le.trans (by simpa only [mul_one] using
        (isNormal_mul_right (L.pos 1)).monotone one_lt_omega0.le)
    · intro q Q Q0 H
      exact ⟨dvd_mul_of_dvd_left (principal_dvd_of_le Q Q0 (L.principal 1) (L.pos 1).ne'
        (H.trans_lt (l.trans aΩ)).le) _,
        dvd_mul_of_dvd_left (principal_dvd_of_le Q Q0 (principal_of_eps E) (one_lt_of_eps E).pos.ne'
        (H.trans_lt l).le) _⟩
  obtain ⟨n,J⟩ := T
  have I := iotaT_eq L M L0 J
  have Div : (ω:O)∣Ω*ω := dvd_mul_of_dvd_left omega_dvd_Omega _
  have Q : argD stdΩ a/Ω=Ω*ω+δ := by
    rw [A,phaseArg,Ordinal.mul_div_cancel _ (L.pos 1).ne']
  rw [muBase,baseΩ_one,muOp,Q,limPart_add_of_omega_dvd Div,I,mixed_cut_chi_zero E D,
    Nat.cast_zero,add_zero,mod_add_of_omega_dvd Div,add_assoc,limPart_add_mod,mixedIndex,cutExp]

theorem repaired_mixed_branch_rho {a δ : O} (E : IsEps a) (D : δ<a) :
    rhoOp (baseΩ a) (mixedIndex a δ)=a*cutExp a δ := by
  have W : (ω:O)∣a*ω := dvd_mul_of_dvd_left
    (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (principal_of_eps E)
      (one_lt_of_eps E).pos.ne' (omega0_le_of_opow_self E)) _
  have L := limPart_add_of_omega_dvd (η:=δ) W
  have MD := mod_add_of_omega_dvd (η:=δ) W
  rw [rhoOp,mixedIndex,mu_log_pow,cutExp,L,MD,mixed_cut_chi_zero E D,Nat.cast_zero,Ordinal.sub_zero,
    add_assoc,limPart_add_mod,baseΩ_zero]

theorem repaired_mixed_branch_mu_lambda {δ i : O}
    (D : δ<secOmegaSuccZero) (B : phaseB δ i<secOmegaSuccZero) (I : i<phaseB δ i) :
    let a := phaseB δ i
    muBase 1 a=mixedIndex a δ ∧
      lambdaOp stdΩ (baseΩ a) a=a*cutExp a δ+logend i := by
  let a := phaseB δ i
  have E := phaseB_eps δ i
  have aI := B.trans (mixed_diagonal_lt_svo.trans svo_lt_oneInf)
  have D0 : δ<a := (arithmetic_before_diagonal_is_proper δ D).trans_le ((phaseB_normal δ).monotone (zero_le : (0:O) ≤ i))
  obtain ⟨AD,Z⟩ := phase_zeta_and_arg D B I
  have Mu := repaired_mu_of_mixed_branch_argument E D0 aI AD
  refine ⟨Mu,?_⟩
  let L := stdLadder
  let M := baseLadder (.inr E)
  have AI : a < infOp 1 := by rwa [infOp_one]
  have T : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E)
      (one_lt_of_eps E).le AI
  have Nz : argD stdΩ a≠0 := AD.trans_ne (mul_pos Ω₁_pos
    ((mul_pos Ω₁_pos omega0_pos).trans_le le_self_add)).ne'
  have P : muOp stdΩ (baseΩ a) a=mixedIndex a δ := by
    simpa only [muBase,baseΩ_one] using Mu
  rw [(lemma_3_14a L M (baseΩ_zero a) T Nz).2,P,repaired_mixed_branch_rho E D0,Z]

theorem full_mixed_branch_mu_agreement_before_diagonal {R : Rows}
    (hR : presents (·≤2) false R) {δ i : O} (W : ω≤δ)
    (D : δ<secOmegaSuccZero) (B : phaseB δ i<secOmegaSuccZero) (I : i<phaseB δ i) :
    let a := phaseB δ i
    muVal R a=muBase 1 a ∧ muBase 1 a=mixedIndex a δ ∧
      lambdaOp stdΩ (baseΩ a) a=a*cutExp a δ+logend i ∧
      lhVal a=mixedGrid R a δ+lhVal (logend δ+logend i) := by
  obtain ⟨M,L⟩ := repaired_mixed_branch_mu_lambda D B I
  obtain ⟨N,S⟩ := exact_mixed_native_mu_wall_at_every_branch_position_before_diagonal hR W D B.le I
  exact ⟨N.trans M.symm,M,L,S⟩

#print axioms mixed_cut_chi_zero
#print axioms repaired_mu_of_mixed_branch_argument
#print axioms repaired_mixed_branch_rho
#print axioms repaired_mixed_branch_mu_lambda
#print axioms full_mixed_branch_mu_agreement_before_diagonal
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchMu
