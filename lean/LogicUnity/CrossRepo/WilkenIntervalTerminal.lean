import LogicUnity.CrossRepo.WilkenIntervalCofinal
import LogicUnity.CrossRepo.HeightStopsSuccessorWalls

/-!
# Slots of the actual terminal block
-/

namespace LogicUnity.CrossRepo.WilkenInterval

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws Min1)
open DotWilkenHeight
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeAllEpsBelowGamma0Walls (all_eps_below_gamma0_bridge)
open WilkenLocation (ExactWall Agreement)

noncomputable section

open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  rowOne_of_rowTwo lt_add_cases)
open RnVeblenOmega (rowOne_refl)
open WilkenBridgeNestedForkGapMu (Ex.and)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local isSuccLimit_gamma0_local
  lt_veblen_zero_of_lt_gamma0)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_le_self lastExp_zero)

set_option maxHeartbeats 900000
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open DotWilkenBridgeVeblenLower (native_mu_ge_veblen_below_A)
open WilkenBridgeFirstBandNativeWalls (opow_logend_dvd)
open WilkenBridgeTransfiniteLastExpNativeWalls (power_slot_tail_of_opow_dvd
  terminal_wall_lastExp_lower_of_mu terminal_lh2_exact_of_mu)
open DotWilkenBridgeBelowGamma (last_veblen_level_of_eps_below_gamma)
open HeightThetaGammaZero (veblenShift)

open HeightStopsTernaryVeblen (kappa_fixed_of_eps_le_nativeChainIndex_one)

abbrev start (a γ : O) := a * (ω : O)^γ
abbrev slot (a γ δ : O) := start a γ + a*δ
abbrev endSlot (a γ δ : O) := slot a γ δ + lhVal (logend δ)

structure Terminal (R : Rows) (a γ : O) : Prop where
  sector : a ≤ nativeChainIndex 1
  ordinary : a ∉ Set.range Ordinal.gamma
  eps : IsEps a
  pos : 0 < γ
  power : muVal R a = (ω : O)^γ
  earlier : ∀ z < a, Realized R z

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a γ δ : O}

theorem logend_zero : logend (0 : O) = 0 := logend_eq_zero_iff.2 (Or.inl rfl)

theorem last_eq (γ : O) : lastExp γ = logend γ := by
  by_cases L : γ = 0
  · rw [L,lastExp_zero,logend_zero]
  simp only [logend, if_neg L, lastExp]

theorem Terminal.answer (D : Terminal R a γ) : a < A :=
  D.sector.trans_lt (nativeChainIndex_lt_A 1)

theorem Terminal.ap (D : Terminal R a γ) : 0 < a := (admissible_epsilon D.eps).1.pos

include hR

theorem Terminal.k (D : Terminal R a γ) : kappaVal R a = a :=
  kappa_fixed_of_eps_le_nativeChainIndex_one hR D.sector D.eps

theorem Terminal.pow_lt (D : Terminal R a γ) : (ω : O)^γ < a := by
  rw [← D.power]
  rcases lt_or_gt_of_ne (epsilon_mu_ne_base hR D.answer D.eps) with h|h
  · exact h
  exact (D.ordinary (self_implies_gamma hR D.eps D.answer (D.k hR) D.earlier h)).elim

theorem Terminal.index_lt (D : Terminal R a γ) : γ < a :=
  (right_le_opow γ one_lt_omega0).trans_lt (D.pow_lt hR)

theorem Terminal.native (D : Terminal R a γ) : nuVal R a ((ω : O)^γ) = start a γ := by
  have N := nuVal_power_exact_of_small hR D.answer D.eps (D.power.trans_lt (D.pow_lt hR))
    D.pos D.power.ge
  rw [D.k hR] at N
  exact N

theorem Terminal.rows (D : Terminal R a γ) : R 1 a (start a γ) ∧ R 1 (start a γ) (lhVal a) := by
  obtain ⟨p,i⟩ := admissible_epsilon D.eps
  have N := nuVal_mem_nuSet hR p D.answer i D.power.ge
  have C := isLh_rowOne_eq_lhVal_of_dvd_min2 hR p D.answer i N.1 N.2.1 N.2.2
  have P := (kappaVal_spec hR D.answer).2.1.1
  rw [D.native hR] at C N
  rw [D.k hR] at P
  exact ⟨(laws hR).between P (Ordinal.le_mul_left a (opow_pos _ omega0_pos)) N.1.2,C.1⟩

theorem Terminal.at_slot (D : Terminal R a γ) (g : 0 < δ) (d : δ ≤ γ) :
    endSlot a γ δ ≤ lhVal a ∧ R 2 (start a γ) (slot a γ δ) ∧
      R 1 (slot a γ δ) (endSlot a γ δ) := by
  have l := (logend_le_self δ).trans_lt (d.trans_lt (D.index_lt hR))
  have J := power_slot_tail_of_opow_dvd hR D.answer D.eps D.pos D.power (D.pow_lt hR)
    _ l δ g d (opow_logend_dvd g.ne')
  dsimp only at J
  rw [D.native hR,D.k hR] at J
  refine ⟨J.1,?_,?_⟩
  · obtain ⟨p,i⟩ := admissible_epsilon D.eps
    have W := rowTwo_nuVal_iff_mem_bar_dvd hR p D.answer i (ξ:=(ω : O)^γ) D.power.ge
      (x:=slot a γ δ)
    rw [D.native hR,D.k hR] at W
    apply W.2
    refine ⟨?_,dvd_add (dvd_mul_right a _) (dvd_mul_right a _)⟩
    rw [blockJBar,if_neg (not_lt_of_ge D.power.le),D.native hR]
    exact ⟨le_self_add,le_self_add.trans J.1⟩
  · rcases (zero_le : 0 ≤ logend δ).eq_or_lt with e|e
    · rw [endSlot,← e,lhVal_zero,add_zero]
      exact rowOne_refl hR _
    exact J.2 e

#print axioms Terminal.pow_lt
#print axioms Terminal.rows
#print axioms Terminal.at_slot

end
end LogicUnity.CrossRepo.WilkenInterval
