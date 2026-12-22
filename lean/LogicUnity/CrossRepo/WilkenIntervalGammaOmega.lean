import LogicUnity.CrossRepo.WilkenIntervalGammaShape

/-!
# Full comparison up to the first limit of levels over Γ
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

def SectionResult (R : Rows) (b : O) : Prop :=
  (∀ a < b, Realized R a) ∧ CompleteBelow R b

def StepAt (R : Rows) (a : O) : Prop :=
  (∀ z < a, Realized R z) →
    Realized R a ∧ (IsEps a → (∀ z < a, ExactWall z) → Agreement R a)

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a b δ η i : O}

theorem collect_section (hR : presents (· ≤ 2) false R) (H : b ≤ nativeChainIndex 1)
    (F : ∀ a < b, StepAt R a) : SectionResult R b := by
  have G : ∀ a < b, Realized R a := by
    intro a
    induction a using Ordinal.lt_wf.induction with
    | h a ih =>
      intro g
      exact (F a g (fun _ p => ih _ p (p.trans g))).1
  exact ⟨G,assemble hR H (fun _ g => (F _ g (fun _ p => G _ (p.trans g))).2)⟩

theorem gamma_coordinates (M : a ∈ Set.range Ordinal.gamma)
    (d : gammaV a 0 ≠ a) : ∃ η < a, ∃ i < a, gammaV η i = a :=
  last_level isNormal_gamma gamma_pos M d

theorem gammaV_below (s : a < gammaV δ 0) (l : δ ≤ a) : gammaV a 0 ≠ a :=
  ((s.trans_le ((veblenWith_left_monotone isNormal_gamma 0) l)).ne).symm

theorem level_lt_of_coord (s : gammaV η i < gammaV δ 0) : η < δ :=
  lt_of_not_ge fun q => s.not_ge (((veblenWith_left_monotone isNormal_gamma 0) q).trans
    ((gammaV_normal η).monotone zero_le))

abbrev gammaOmega : O := gammaV ω 0

theorem gammaOmega_le : gammaOmega ≤ nativeChainIndex 1 := by
  have g : (ω : O) ≤ phiOmega00 :=
    omega0_lt_gamma0_local.le.trans RnTernaryVeblen.gamma0_lt_phiOmega00.le
  exact (((veblenWith_left_monotone isNormal_gamma 0) g).trans_eq
    DotWilkenBridgePhaseDerivative.ternary_limit_gamma_diagonal).trans phiOmega00_le_valueIndex_chain2

theorem firstGammaFixed_lt : firstGammaFixed < gammaOmega := by
  have H := (veblenWith_zero_strictMono isNormal_gamma gamma_pos)
    (one_lt_omega0 : (1:O) < ω)
  dsimp only at H
  rw [veblenWith_one isNormal_gamma] at H
  exact H

include hR

theorem ordinary_step (B : a < nativeChainIndex 1) (M : a ∉ Set.range Ordinal.gamma) :
    StepAt R a :=
  fun G => ⟨realized_of_ordinary hR B.le G M,fun E => ordinary_agreement hR B E M G⟩

theorem gammaV_step (B : gammaV η i < nativeChainIndex 1)
    (u : η < gammaV η i) (p : i < gammaV η i)
    (F : (∀ z < gammaV η i, Realized R z) → GammaShape R η i) :
    StepAt R (gammaV η i) :=
  fun G => ⟨(F G).realized,fun _ => (F G).agreement hR u B p⟩

theorem before_gamma_omega : SectionResult R gammaOmega := by
  refine collect_section hR gammaOmega_le ?_
  intro a s
  have B := s.trans_le gammaOmega_le
  by_cases M : a ∈ Set.range Ordinal.gamma
  · have l : (ω:O) ≤ a := by
      obtain ⟨j,rfl⟩ := M
      exact omega0_lt_gamma0_local.le.trans (isNormal_gamma.monotone zero_le)
    obtain ⟨η,u,i,p,rfl⟩ := gamma_coordinates M (gammaV_below s l)
    exact gammaV_step hR B u p (finite_gamma_shape hR u B.le p (level_lt_of_coord s))
  exact ordinary_step hR B M

theorem through_gamma_fixed : CompleteThrough R firstGammaFixed :=
  (before_gamma_omega hR).2.through firstGammaFixed_lt

#print axioms collect_section
#print axioms gammaOmega_le
#print axioms before_gamma_omega
#print axioms through_gamma_fixed

end
end LogicUnity.CrossRepo.WilkenInterval
