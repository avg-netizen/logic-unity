import LogicUnity.CrossRepo.WilkenIntervalCoordinates

/-!
# Every native wall at epsilon indices below the first fixed point of Γ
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

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a i t γ : O}
include hR

theorem realized_of_ordinary (s : a ≤ nativeChainIndex 1)
    (G : ∀ z < a, Realized R z) (M : a ∉ Set.range Ordinal.gamma) : Realized R a := by
  by_cases E : IsEps a
  · obtain ⟨γ,g,p,t,l,rfl⟩ := binary_coordinates E M
    exact ((terminal_sector hR p l g s G).result hR l).1
  exact realized_non_eps hR (s.trans_lt (nativeChainIndex_lt_A 1)) E G

theorem realized_before_gamma_fixed (s : a < firstGammaFixed) : Realized R a := by
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    have G : ∀ z < a, Realized R z := fun _ p => ih _ p (p.trans s)
    have H := s.le.trans firstGammaFixed_le
    by_cases M : a ∈ Set.range Ordinal.gamma
    · obtain ⟨i,rfl⟩ := M
      exact (gamma_result hR H (proper_gamma_index s) G).1
    exact realized_of_ordinary hR H G M

theorem native_gamma (s : Ordinal.gamma i < firstGammaFixed) :
    let a := Ordinal.gamma i
    muVal R a = a*ω ∧
    lhVal a = nuVal R a (a*ω) + a*(a+1) + lhVal (logend i) :=
  (gamma_result hR (s.le.trans firstGammaFixed_le) (proper_gamma_index s)
    (fun _ g => realized_before_gamma_fixed hR (g.trans s))).2

theorem native_proper_before_gamma_fixed (p : 0 < γ) (l : t < veblen γ t)
    (g : γ < veblen γ t) (s : veblen γ t < firstGammaFixed) :
    let a := veblen γ t
    muVal R a = (ω : O)^γ ∧
    lhVal a = a * (ω : O)^γ + a * γ + lhVal (logend γ) + lhVal (logend t) := by
  have D := terminal_sector hR p l g (s.le.trans firstGammaFixed_le)
    (fun _ u => realized_before_gamma_fixed hR (u.trans s))
  exact ⟨D.power,(D.result hR l).2⟩

theorem native_shape_before_gamma_fixed (s : a < firstGammaFixed) (E : IsEps a) :
    (∃ i < a, Ordinal.gamma i = a ∧ muVal R a = a*ω ∧
      lhVal a = nuVal R a (a*ω) + a*(a+1) + lhVal (logend i)) ∨
    (∃ γ < a, 0 < γ ∧ ∃ t < a, veblen γ t = a ∧ muVal R a = (ω : O)^γ ∧
      lhVal a = a * (ω : O)^γ + a * γ + lhVal (logend γ) + lhVal (logend t)) := by
  by_cases M : a ∈ Set.range Ordinal.gamma
  · obtain ⟨i,rfl⟩ := M
    exact .inl ⟨i,proper_gamma_index s,rfl,native_gamma hR s⟩
  obtain ⟨γ,g,p,t,l,rfl⟩ := binary_coordinates E M
  exact .inr ⟨γ,g,p,t,l,rfl,native_proper_before_gamma_fixed hR p l g s⟩

#print axioms realized_before_gamma_fixed
#print axioms native_gamma
#print axioms native_proper_before_gamma_fixed
#print axioms native_shape_before_gamma_fixed

end
end LogicUnity.CrossRepo.WilkenInterval
