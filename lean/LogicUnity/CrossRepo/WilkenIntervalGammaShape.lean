import LogicUnity.CrossRepo.WilkenIntervalPhaseGrid

/-!
# A finite level over Γ and its two residual wall obligations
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

/-- Full native data corresponding to the repaired formula in
gammaV_repaired. Both residual coordinates are retained. -/
def GammaShape (R : Rows) (η i : O) : Prop :=
  let a := gammaV η i
  Realized R a ∧ muVal R a = phase a (1+η) ∧
    lhVal a = crest R a (1+η) + lhVal (logend η) + lhVal (logend i)

variable {R : Rows} (hR : presents (· ≤ 2) false R) {η i : O}

theorem GammaShape.realized (H : GammaShape R η i) : Realized R (gammaV η i) := H.1

theorem logend_finite (g : η < ω) : logend η = 0 := by
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 g
  cases n with
  | zero => rw [Nat.cast_zero,logend_zero]
  | succ n => rw [Nat.cast_succ,logend_add_one]

include hR

theorem finite_gamma_shape (u : η < gammaV η i) (s : gammaV η i ≤ nativeChainIndex 1)
    (p : i < gammaV η i) (h : η < ω) (G : ∀ z < gammaV η i, Realized R z) :
    GammaShape R η i := by
  have D := gammaV_phase hR u s
  have L := gammaV_lower hR u s p
  have Z := logend_finite h
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 h
  obtain ⟨F,H,B,w⟩ := D.finite_forcing hR n le_rfl
  have Y := D.basic_result hR (gammaV_normal _) p G L H B w
  unfold GammaShape
  dsimp only
  rw [Z,lhVal_zero,add_zero]
  exact Y

theorem GammaShape.agreement (H : GammaShape R η i) (u : η < gammaV η i)
    (B : gammaV η i < nativeChainIndex 1) (p : i < gammaV η i)
    (W : ∀ z < gammaV η i, ExactWall z) : Agreement R (gammaV η i) := by
  obtain ⟨U,V⟩ := gammaV_repaired (B.trans_eq HeightChainUpper.host) u p
  have D := gammaV_phase hR u B.le
  obtain ⟨_,M,L⟩ := H
  have C := grid_of_cap hR B D.eps (M.trans U.symm)
  have J := C.2.2 _ M.ge
  have Y := W _ ((logend_le_self η).trans_lt u)
  have Z := W _ ((logend_le_self i).trans_lt p)
  refine ⟨C.1,C.2.1,C.2.2,?_⟩
  unfold ExactWall at Y Z
  rw [L,V,crest,J,D.k hR,Y,Z,U,phase]

#print axioms finite_gamma_shape
#print axioms GammaShape.agreement

end
end LogicUnity.CrossRepo.WilkenInterval
