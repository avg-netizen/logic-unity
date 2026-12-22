import LogicUnity.CrossRepo.WilkenIntervalGridForce

/-!
# A normal grid throughout the first hierarchy over Γ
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

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a η j : O}
include hR

theorem Phase.grid (D : Phase R a (1+η)) :
    Grid R a (phase a (1+η)) η (phaseSlot R a η) := by
  have kp := (native_kappa_gt_one hR D.answer D.eps).pos
  refine ⟨D.answer,D.eps,D.adm,?_,fun _ g => D.slot_two hR g,?_⟩
  · exact (isNormal_add_right (phaseRoot R a η)).comp
      ((isNormal_mul_right kp).comp ((isNormal_add_right a).comp (isNormal_add_right 1)))
  intro t g L
  apply grid_only hR D.answer D.eps D.adm (D.slot_mem hR g)
  rw [one_add_of_omega0_le (omega0_le_of_isSuccLimit L)]
  have q := g.trans_lt (le_add_self.trans_lt D.small)
  exact (DotWilkenBridgeLimitPhaseWall.relative_off_grid_limit_wall D.eps q L).1

theorem Phase.first_tail (D : Phase R a (1+η)) :
    crest R a (1+η) + lhVal (logend η) ≤ lhVal a := by
  have X := D.grid hR
  exact X.reach hR le_rfl (X.last hR (le_add_self.trans_lt D.small) le_rfl)

theorem Phase.forcing (D : Phase R a (1+η)) (G : ∀ z < a, Realized R z) :
    ∃ F, Forces R (gammaV η) F ∧ Portable R F ∧
      F (phaseRoot R a η) (crest R a (1+η) + lhVal (logend η)) :=
  (D.grid hR).force hR isNormal_gamma (triple_forces hR) (portable_triple hR) (D.initial hR)
    (le_add_self.trans_lt D.small) G le_rfl

theorem Phase.sum_lt (D : Phase R a (1+η)) (l : j < a) :
    lhVal (logend η) + lhVal j < kappaVal R a := by
  have U := (logend_le_self η).trans_lt (le_add_self.trans_lt D.small)
  have K := D.k hR
  rw [K]
  exact addIndecomp_add_lt (admissible_epsilon D.eps).2
    ((lhVal_lt_kappaVal_of_lt hR U D.answer).trans_eq K)
    ((lhVal_lt_kappaVal_of_lt hR l D.answer).trans_eq K)

theorem Phase.shift_end (D : Phase R a (1+η)) (l : j < a) :
    Shift R (crest R a (1+η) + lhVal (logend η)) (lhVal j) := by
  have U := (logend_le_self η).trans_lt (le_add_self.trans_lt D.small)
  have H := Shift.wall hR (U.trans D.answer) (lhVal j)
  obtain ⟨q,E⟩ := (D.grid hR).dvd hR le_rfl
  rw [slot_final] at E
  have K := Shift.kcell hR D.eps D.answer q (D.sum_lt hR l).le
  rw [← E] at K
  intro u v p g m
  have B := H p g m
  have X := K (p.trans_le le_add_self) ((add_le_add_iff_left _).2 g)
    ((add_le_add_iff_left _).2 m)
  rw [add_assoc _ (lhVal (logend η)) u,add_assoc _ (lhVal (logend η)) v]
  exact ⟨fun h => X.1 (B.1 h),fun h => X.2 (B.2 h)⟩

#print axioms Phase.grid
#print axioms Phase.first_tail
#print axioms Phase.forcing
#print axioms Phase.shift_end

end
end LogicUnity.CrossRepo.WilkenInterval
