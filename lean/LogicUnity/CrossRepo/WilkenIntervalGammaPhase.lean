import LogicUnity.CrossRepo.WilkenIntervalBeforeGammaFixed
import LogicUnity.CrossRepo.DotWilkenBridgePhaseDerivative

/-!
# The shifted phase of the full hierarchy over Γ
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

variable {R : Rows} (hR : presents (· ≤ 2) false R) {η i a : O}

theorem gammaV_normal (η : O) : IsNormal (gammaV η) :=
  isNormal_veblenWith isNormal_gamma η

theorem gammaV_fix {δ : O} (g : δ < η) (t : O) :
    gammaV δ (gammaV η t) = gammaV η t := veblenWith_veblenWith_of_lt isNormal_gamma g _

theorem one_plus_small (E : IsEps a) (g : η < a) : 1+η < a :=
  (principal_of_eps E) (one_lt_of_eps E) g

include hR

/-- The initial Γ level already admits a·ω. At each successor
use the strict phase of the fixed point of the preceding level. -/
theorem gammaV_admitted (η : O) : ∀ i, η < gammaV η i → gammaV η i ≤ nativeChainIndex 1 →
    phase (gammaV η i) (1+η) ≤ muVal R (gammaV η i) := by
  induction η using Ordinal.limitRecOn with
  | zero =>
    intro i _ s
    rw [gammaV,veblenWith_zero,add_zero]
    rw [gammaV,veblenWith_zero] at s
    exact (gamma_phase hR _ s).adm
  | add_one η ih =>
    intro i g s
    have E := gammaV_eps (η+1) i
    have N := one_plus_small E ((lt_add_one η).trans g)
    have B := strict_phase_at_normal_fixed hR (one_pos.trans_le le_self_add) N
      (gammaV η) (gammaV_normal _) (gammaV_eps η)
      (fun j q H => ih j (le_add_self.trans_lt q) H) (gammaV_fix (lt_add_one η) i) s
    rw [← add_assoc]
    exact next_phase_of_strict hR (s.trans_lt (nativeChainIndex_lt_A 1)) E B
  | limit η L _ =>
    intro i g s
    rw [one_add_of_omega0_le (omega0_le_of_isSuccLimit L)]
    exact phase_admitted_on_gamma_veblen hR η i g s

theorem gammaV_phase (u : η < gammaV η i) (s : gammaV η i ≤ nativeChainIndex 1) :
    Phase R (gammaV η i) (1+η) :=
  ⟨s,gammaV_eps _ _,one_pos.trans_le le_self_add,one_plus_small (gammaV_eps _ _) u,
    gammaV_admitted hR _ _ u s⟩

theorem gammaV_lower (u : η < gammaV η i) (s : gammaV η i ≤ nativeChainIndex 1)
    (l : i < gammaV η i) :
    crest R (gammaV η i) (1+η) + lhVal (logend i) ≤ lhVal (gammaV η i) :=
  normal_phase_lower hR (gammaV_normal η)
    (fun _ q => gammaV_phase hR (le_add_self.trans_lt q)) (gammaV_phase hR u s) l

#print axioms gammaV_admitted
#print axioms gammaV_phase
#print axioms gammaV_lower

end
end LogicUnity.CrossRepo.WilkenInterval
