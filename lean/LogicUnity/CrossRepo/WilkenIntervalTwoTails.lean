import LogicUnity.CrossRepo.WilkenIntervalCarry

/-!
# Successor and limit transfer with both terminal exponents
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
open Alexander313.Carlson (coreBound)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le cofinal_opow_dvd)
open DotWilkenBridgePowerTerminal (powerTail)
open DotWilkenBridgePowerCopy (power_tail_succ_of_cofinal_copy)
open private dvd_pos_le lhVal_succ_eq from LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a γ j : O}
include hR

theorem Terminal.step (D : Terminal R a γ) (l : j < a) (J : j+1 < A)
    (V : endSlot a γ γ + lhVal j ≤ lhVal a)
    (C : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Terminal R b γ ∧ endSlot b γ γ + lhVal j ≤ lhVal b) :
    endSlot a γ γ + lhVal (j+1) ≤ lhVal a := by
  let d := lhVal (logend γ) + lhVal j
  have dl : d < kappaVal R a := (D.sum_lt hR le_rfl l).trans_eq (D.k hR).symm
  have H : DotWilkenBridgePowerTerminal.powerTail R a γ d ≤ lhVal a :=
    (D.end_add hR _).symm.trans_le V
  have B := HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt
    (H.trans_lt (lhVal_lt_coreBound D.answer))
  have S := power_tail_succ_of_cofinal_copy hR D.answer D.eps D.pos D.power (D.pow_lt hR)
    dl H (fun z h => by
      obtain ⟨b,u,v,M,E⟩ := C z h
      exact ⟨b,u,v,M.eps,M.power,(M.end_add hR _).symm.trans_le E⟩) B
  rw [lhVal_succ_eq hR J,← add_assoc,D.end_add hR]
  exact (kappaVal_spec hR D.answer).2.1.2 S

theorem Terminal.limit (D : Terminal R a γ) (l : j < a) (L : IsSuccLimit j)
    (G : ∀ i < j, endSlot a γ γ + lhVal i ≤ lhVal a) :
    endSlot a γ γ + lhVal j ≤ lhVal a := by
  have h := l.trans D.answer
  have reach : endSlot a γ γ + kappaVal R j ≤ lhVal a := by
    by_contra! g
    let y := lhVal a - endSlot a γ γ
    have E : endSlot a γ γ + y = lhVal a := Ordinal.add_sub_cancel_of_le (D.base hR)
    have U := (add_lt_add_iff_left _).1 (E.trans_lt g)
    have I := (lt_kappaVal_iff_kIndex_lt hR h).1 U
    have K := L.add_one_lt I
    have M := (kIndex_eq_iff_mem_compI hR (I.trans h)).1 rfl
    have Y : y < lhVal (kIndex y + 1) := by
      rw [lhVal_succ_eq hR (K.trans h)]
      exact Order.lt_add_one_iff.2 M.2
    exact ((add_lt_add_iff_left (endSlot a γ γ)).2 Y).not_ge ((G _ K).trans_eq E.symm)
  have Z := D.shift_end hR le_rfl l
  have J := (Z (L.pos.trans_le (le_kappaVal hR h)) (kappaVal_le_lhVal hR h) le_rfl).1
    (kappaVal_spec hR h).2.1.1
  have A := kappaVal_spec hR D.answer
  have F := (laws hR).between A.2.1.1 ((D.base_le hR).trans le_self_add) reach
  exact A.2.1.2 ((laws hR).trans F J)

#print axioms Terminal.step
#print axioms Terminal.limit

end
end LogicUnity.CrossRepo.WilkenInterval
