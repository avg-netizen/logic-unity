import LogicUnity.CrossRepo.WilkenIntervalPhaseBoth

/-!
# All ordinals below the second ternary plane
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
open HeightStopsTernaryVeblen (kappa_fixed_of_eps_le_nativeChainIndex_one)
open DotWilkenBridgeGammaRooms (gamma_epsilon gamma_admits_first_omega_phase)
open DotWilkenBridgeHigherPhaseBar (phase)
open DotWilkenBridgeArbitraryPhaseRooms (crest Room wall_of_room room_of_wall
  higher_room_succ_of_cofinal zero_room phase_crest_gate_exact)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le cofinal_opow_dvd)
open WilkenBridgeFirstBandNativeWalls (opow_logend_dvd)
open private dvd_pos_le lhVal_succ_eq from LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls
open WilkenLocation (grid_of_cap)
open WilkenBridgeNonEpsilonReduction (below_BHO_exactWall_iff_eps below_BHO_kappa_eq_of_exactWall)
open WilkenBridgeAllEpsBelowBHOWalls (below_BHO_repaired_global_wall_split)
open DotWilkenBridgePhaseDerivative (phase_admitted_on_gamma_veblen
  strict_phase_at_normal_fixed next_phase_of_strict)
open DotWilkenBridgeMarkedNativeCut (cutGrid native_marked_critical_triple)
open RnTernaryVeblen (phiOmega00 phiOmega00_le_valueIndex_chain2)
open Alexander313.Carlson (coreBound)
open RnKappaIndex (rows1_closed)
open RnSerialCalibration (rows2_rows1 rows_le rows_refl)
open R3FirstLaws (row_succ_respects)
open DotAnswerCoreWall (rel1 on_grid)
open DotWilkenBridgeNativeCellFold (bar_bounds)
open private rowTwo_trans dvd_of_add_lt_cancel from
  LogicUnity.CrossRepo.WilkenBridgeTransfiniteLastExpNativeWalls

open RnTernaryVeblen (sec sec_one_eq_gamma sec_succ_eq sec_lt_phiOmega00 tveb)

abbrev secondPlane : O := sec 2 0

theorem sec_two_eq : sec 2 = deriv (fun x => gammaV x 0) := by
  rw [show 2 = 1+1 from rfl,sec_succ_eq]
  simp only [tveb,sec_one_eq_gamma,gammaV]

theorem secondPlane_lt : secondPlane < nativeChainIndex 1 :=
  (sec_lt_phiOmega00 2).trans_le phiOmega00_le_valueIndex_chain2

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a η i : O}

theorem off_gamma_diagonal (s : a < secondPlane) : gammaV a 0 ≠ a := by
  intro e
  obtain ⟨j,h⟩ := (mem_range_deriv (isNormal_veblenWith_zero isNormal_gamma gamma_pos)).2 e
  rw [secondPlane,sec_two_eq] at s
  exact s.not_ge (((isNormal_deriv _).monotone (zero_le : 0 ≤ j)).trans_eq h)

include hR

theorem gammaV_shape (u : η < gammaV η i) (s : gammaV η i ≤ nativeChainIndex 1)
    (p : i < gammaV η i) (G : ∀ z < gammaV η i, Realized R z) :
    GammaShape R η i := by
  have D := gammaV_phase hR u s
  obtain ⟨F,H,B,w⟩ := D.forcing hR G
  obtain ⟨l,d,r⟩ := D.root hR
  have k := D.k hR
  have cp := D.ap.trans_le (k.ge.trans l)
  have j := (logend_le_self _).trans_lt p
  have m : gammaV η i ≤ kappaVal R (gammaV η i) * (gammaV η i + (1+η)) :=
    k.ge.trans (Ordinal.le_mul_left _ (D.pos.trans_le le_add_self))
  have Z := forced_wall hR (gammaV_normal η) rfl p D.eps D.answer k G cp d r
    (((add_le_add_iff_left _).2 m).trans le_self_add) (D.shift_end hR j)
    (D.carry_lower hR p) H B w
  refine ⟨Z.1,?_,Z.2⟩
  have A := Z.2
  rw [add_assoc] at A
  exact D.exact hR (D.sum_lt hR j) A

theorem step_below_second (B : a < nativeChainIndex 1) (h : gammaV a 0 ≠ a) : StepAt R a := by
  by_cases M : a ∈ Set.range Ordinal.gamma
  · obtain ⟨η,u,i,p,rfl⟩ := gamma_coordinates M h
    exact gammaV_step hR B u p (gammaV_shape hR u B.le p)
  exact ordinary_step hR B M

/-- Includes all points φ(1,η,i) with proper coordinates below φ(2,0,0)
and every gap between them, with the two full residual walls. -/
theorem before_second_plane : SectionResult R secondPlane :=
  collect_section hR secondPlane_lt.le fun _ s =>
    step_below_second hR (s.trans secondPlane_lt) (off_gamma_diagonal s)

#print axioms off_gamma_diagonal
#print axioms gammaV_shape
#print axioms step_below_second
#print axioms before_second_plane

end
end LogicUnity.CrossRepo.WilkenInterval
