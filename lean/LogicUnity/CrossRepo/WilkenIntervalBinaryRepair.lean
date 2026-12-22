import LogicUnity.CrossRepo.WilkenIntervalPolyDegree

/-!
# Repaired binary calculation with both coordinates proper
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

variable {a γ t : O}

theorem primary_theta (e : IsEps a) (h : a < oneInf stdΩ) : IsTheta0 stdΩ a := by
  have H := h.trans (oneInf_lt stdLadder)
  exact ⟨(TLim_zero_iff_lt_oneInf stdLadder H).2 h, (epsP₁₉ e).1,
    (stdΩ_zero ▸ (one_lt_of_eps e).le : stdΩ 0 ≤ a),H⟩

theorem lambda_from_mu (e : IsEps a) (h : a < oneInf stdΩ)
    (d : argD stdΩ a ≠ 0) :
    lambdaOp stdΩ (baseΩ a) a = rhoOp (baseΩ a) (muBase 1 a) + zetaDeg stdΩ a := by
  rw [muBase,baseΩ_one]
  exact (lemma_3_14a stdLadder (baseLadder (.inr e)) (baseΩ_zero a) (primary_theta e h) d).2

theorem binary_arithmetic (e : IsEps a) (h : a < oneInf stdΩ)
    (D : argD stdΩ a = Ω * γ) (g : 0 < γ) (i : γ < a) :
    muBase 1 a = (ω : O)^γ ∧
    lambdaOp stdΩ (baseΩ a) a = a * γ + zetaDeg stdΩ a := by
  have low : limPart γ < baseΩ a 0 := by
    rw [baseΩ_zero]
    exact (Ordinal.mul_div_le γ ω).trans_lt i
  have J := iotaT_eq stdLadder (baseLadder (.inr e)) h (IT.par low)
  have M : muBase 1 a = (ω : O)^γ := by
    unfold muBase
    rw [baseΩ_one,muOp,D,Ordinal.mul_div_cancel _ (stdLadder.pos 1).ne']
    change (ω : O)^(iotaT stdΩ (baseΩ a) (limPart γ) +
      ↑(chi (baseΩ a) (iotaT stdΩ (baseΩ a) (limPart γ))) + γ%ω) = (ω:O)^γ
    rw [J,chi_of_lt low,Nat.cast_zero,add_zero,limPart_add_mod]
  refine ⟨M,?_⟩
  have NZ : argD stdΩ a ≠ 0 := by rw [D]; exact (mul_pos (stdLadder.pos 1) g).ne'
  rw [lambda_from_mu e h NZ,M,rhoOp,baseΩ_zero,mu_log_pow,chi_of_lt low,Nat.cast_zero,
    Ordinal.sub_zero,limPart_add_mod]

theorem binary_repaired (g : 0 < γ) (i : γ < veblen γ t)
    (p : t < veblen γ t) (s : veblen γ t < towerID 1) :
    let a := veblen γ t
    muBase 1 a = (ω : O)^γ ∧
    (trackingPair [] a).total =
      fixedOps.nu [a] (muBase 1 a) + a * γ +
        (trackingPair [] (logend γ)).total + (trackingPair [] (logend t)).total := by
  have E : ∀ x, IsEps (value [γ] x) := fun x => base_fixes (isNormal_opow one_lt_omega0)
    (by simp) g [] x
  have H := eps_first_sector_bho_inf s.le
  have W : veblen γ t < oneInf stdΩ := by simpa only [infOp,baseΩ_one] using H
  have B : ∀ c ∈ [γ], c < veblen γ t := by simp [i]
  obtain ⟨D,Z⟩ := argument_poly E (W.trans (oneInf_lt stdLadder)) B p
  have U : argD stdΩ (veblen γ t) = Ω * γ := by
    change argD stdΩ (veblen γ t) = poly [γ] 0 at D
    simpa [poly] using D
  obtain ⟨M,L⟩ := binary_arithmetic (E t) W U g i
  have G : zetaDeg stdΩ (veblen γ t) < veblen γ t :=
    Z.trans_lt ((logend_le_self t).trans_lt p)
  have V := below_BHO_small_exp_global_wall (x:=γ) (k:=0) s (E t)
    (by rw [Nat.cast_zero,add_zero]; exact L)
    (by simpa only [Nat.cast_zero,add_zero] using g)
    (by simpa only [Nat.cast_zero,add_zero] using i) G
  refine ⟨M,?_⟩
  change zetaDeg stdΩ (veblen γ t) = logend t at Z
  simpa only [Nat.cast_zero,add_zero,Z] using V.1

#print axioms primary_theta
#print axioms binary_arithmetic
#print axioms binary_repaired

end
end LogicUnity.CrossRepo.WilkenInterval
