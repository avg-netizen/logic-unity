import LogicUnity.CrossRepo.WilkenIntervalSlot

/-!
# Translating past the first exponent at an arbitrary terminal block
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

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a γ δ j : O}
include hR

theorem Terminal.sum_lt (D : Terminal R a γ) (d : δ ≤ γ) (l : j < a) :
    lhVal (logend δ) + lhVal j < a := by
  have U := (logend_le_self δ).trans_lt (d.trans_lt (D.index_lt hR))
  have K := D.k hR
  exact addIndecomp_add_lt (admissible_epsilon D.eps).2
    ((lhVal_lt_kappaVal_of_lt hR U D.answer).trans_eq K)
    ((lhVal_lt_kappaVal_of_lt hR l D.answer).trans_eq K)

/-- First translate by the wall of the last exponent of δ, then
into the cell at δ. This retains the entire first summand when
logend δ is infinite. -/
theorem Terminal.shift_end (D : Terminal R a γ) (d : δ ≤ γ) (l : j < a) :
    Shift R (endSlot a γ δ) (lhVal j) := by
  have U := (logend_le_self δ).trans_lt (d.trans_lt (D.index_lt hR))
  have H := Shift.wall hR (U.trans D.answer) (lhVal j)
  have K := Shift.kcell hR D.eps D.answer ((ω : O)^γ + δ)
    ((D.sum_lt hR d l).le.trans_eq (D.k hR).symm)
  rw [D.k hR,mul_add] at K
  intro u v p g m
  have B := H p g m
  have X := K (p.trans_le le_add_self) ((add_le_add_iff_left _).2 g)
    ((add_le_add_iff_left _).2 m)
  rw [endSlot,slot,start,add_assoc _ (lhVal (logend δ)) u,add_assoc _ (lhVal (logend δ)) v]
  exact ⟨fun h => X.1 (B.1 h),fun h => X.2 (B.2 h)⟩

theorem Terminal.end_add (D : Terminal R a γ) (u : O) :
    endSlot a γ γ + u = powerTail R a γ (lhVal (logend γ) + u) := by
  rw [powerTail,D.k hR,mul_add,endSlot,slot,start,add_assoc _ (lhVal (logend γ)) u]

theorem Terminal.base (D : Terminal R a γ) : endSlot a γ γ ≤ lhVal a :=
  (D.at_slot hR D.pos le_rfl).1

theorem Terminal.base_le (D : Terminal R a γ) : kappaVal R a ≤ endSlot a γ γ := by
  rw [D.k hR]
  exact ((Ordinal.le_mul_left a (opow_pos γ omega0_pos)).trans le_self_add).trans le_self_add

#print axioms Terminal.sum_lt
#print axioms Terminal.shift_end
#print axioms Terminal.end_add
#print axioms Terminal.base

end
end LogicUnity.CrossRepo.WilkenInterval
