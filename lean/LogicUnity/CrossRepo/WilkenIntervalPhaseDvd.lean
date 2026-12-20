import LogicUnity.CrossRepo.WilkenIntervalPhase

/-!
# The full last wall at a normal family of admitted phases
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

variable {R : Rows} (hR : presents (· ≤ 2) false R)
  {f : O → O} {η t : O}

theorem cofinal_proper (N : IsNormal f) {j z : O}
    (htp : 0 < t) (l : t < f t) (h : z < f t) (hdvd : (ω : O)^(j+1) ∣ t) :
    ∃ b, 0 < b ∧ b < t ∧ b < f b ∧ z < f b ∧ (ω : O)^j ∣ b := by
  have ht_lim : IsSuccLimit t := by
    have hω_dvd : (ω : O) ∣ t := by
      simpa only [opow_one] using
        dvd_trans (opow_dvd_opow_of_le (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one j)))) hdvd
    obtain ⟨q, hq⟩ := hω_dvd
    have hqp : 0 < q := by
      by_contra! hq0
      rw [nonpos_iff_eq_zero.1 hq0, mul_zero] at hq
      exact htp.ne' hq
    rw [hq]
    exact Ordinal.isSuccLimit_mul_left isSuccLimit_omega0 hqp
  obtain ⟨δ,k,W⟩ := (N.lt_iff_exists_lt ht_lim).1 (max_lt h l)
  obtain ⟨β,i,b,d⟩ := cofinal_opow_dvd htp hdvd δ k
  have B := W.trans (N.strictMono i)
  exact ⟨β,zero_le.trans_lt i,b,b.trans ((le_max_right _ _).trans_lt B),
    (le_max_left _ _).trans_lt B,d⟩

include hR

theorem normal_phase_dvd (N : IsNormal f)
    (C : ∀ b, η < f b → f b ≤ nativeChainIndex 1 → Phase R (f b) η) :
    ∀ j t : O, 0 < t → t < f t → Phase R (f t) η → (ω : O)^j ∣ t →
      crest R (f t) η + lhVal j ≤ lhVal (f t) := by
  intro j
  induction j using Ordinal.limitRecOn with
  | zero =>
    intro t _ _ D _
    rw [lhVal_zero,add_zero]
    exact D.base hR
  | add_one j ih =>
    intro t p l D d
    have J := ((right_le_opow (j+1) one_lt_omega0).trans (dvd_pos_le p d)).trans_lt l
    have M := dvd_trans (opow_dvd_opow_of_le (lt_add_one j).le) d
    refine D.step hR J (ih _ p l D M) ?_
    intro z h
    obtain ⟨b,q,B,G,H,m⟩ := cofinal_proper N p l (max_lt (max_lt h D.small)
      ((lt_add_one j).trans J)) d
    have U := N.strictMono B
    have W := (le_max_left _ _).trans_lt H
    have P := C b ((le_max_right _ _).trans_lt W) (U.le.trans D.sector)
    exact ⟨_,(le_max_left _ _).trans_lt W,U,P,(le_max_right _ _).trans_lt H,ih b q G P m⟩
  | limit j L ih =>
    intro t p l D d
    have J := ((right_le_opow j one_lt_omega0).trans (dvd_pos_le p d)).trans_lt l
    exact D.limit hR J L fun i g =>
      ih i g t p l D (dvd_trans (opow_dvd_opow_of_le g.le) d)

theorem normal_phase_lower (N : IsNormal f)
    (C : ∀ b, η < f b → f b ≤ nativeChainIndex 1 → Phase R (f b) η)
    (D : Phase R (f t) η) (l : t < f t) :
    crest R (f t) η + lhVal (logend t) ≤ lhVal (f t) := by
  rcases (zero_le : 0 ≤ t).eq_or_lt with e|p
  · subst t
    rw [logend_zero,lhVal_zero,add_zero]
    exact D.base hR
  exact normal_phase_dvd hR N C _ _ p l D (opow_logend_dvd p.ne')

#print axioms cofinal_proper
#print axioms normal_phase_dvd
#print axioms normal_phase_lower

end
end LogicUnity.CrossRepo.WilkenInterval
