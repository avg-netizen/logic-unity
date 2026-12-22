import LogicUnity.CrossRepo.WilkenIntervalGammaPhase
import LogicUnity.CrossRepo.WilkenIntervalLevelAdd

/-!
# Actual configurations at finite levels over Γ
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

abbrev phaseRoot (R : Rows) (a η : O) := nuVal R a (phase a (1+η))
abbrev phaseSlot (R : Rows) (a η j : O) :=
  phaseRoot R a η + kappaVal R a * (a+(1+j))

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a η j k : O}

theorem slot_final (R : Rows) (a η : O) : phaseSlot R a η η = crest R a (1+η) := rfl

include hR

theorem Phase.slot_lt (D : Phase R a (1+η)) (g : j < k) :
    phaseSlot R a η j < phaseSlot R a η k :=
  (add_lt_add_iff_left _).2 ((isNormal_mul_right (native_kappa_gt_one hR D.answer D.eps).pos).strictMono
    ((add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 g)))

theorem Phase.slot_mem (D : Phase R a (1+η)) (g : j ≤ η) :
    phaseSlot R a η j ∈ blockJBar R a (phase a (1+η)) := by
  have H : phaseSlot R a η j ≤ crest R a (1+η) := by
    rcases g.eq_or_lt with rfl|l
    · exact le_rfl
    exact (D.slot_lt hR l).le
  have B := (zero_room hR D.answer D.eps D.pos D.small D.adm).2
  rw [add_zero] at B
  rw [blockJBar] at B ⊢
  split_ifs at B ⊢
  · exact ⟨le_self_add,H.trans_lt B.2⟩
  · exact ⟨le_self_add,H.trans B.2⟩

theorem Phase.slot_two (D : Phase R a (1+η)) (g : j ≤ η) :
    R 2 (phaseRoot R a η) (phaseSlot R a η j) := by
  obtain ⟨p,i⟩ := admissible_epsilon D.eps
  exact (rowTwo_nuVal_iff_mem_bar_dvd hR p D.answer i D.adm).2
    ⟨D.slot_mem hR g,dvd_add (D.root hR).2.1 (dvd_mul_right _ _)⟩

theorem Phase.initial (D : Phase R a (1+η)) :
    triple R (phaseRoot R a η) (phaseSlot R a η 0) := by
  have B := D.slot_mem hR (zero_le : 0 ≤ η)
  rw [phaseSlot,add_zero] at B ⊢
  obtain ⟨p,q,r,s,t,_⟩ := native_marked_critical_triple hR D.answer D.eps D.adm B
  exact ⟨⟨_,⟨p,r⟩,q,t⟩,s⟩

theorem Phase.finite_forcing (D : Phase R a (1+η)) (n : ℕ) (g : (n : O) ≤ η) :
    ∃ F, Forces R (gammaV (n:O)) F ∧ Portable R F ∧
      F (phaseRoot R a η) (phaseSlot R a η n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,gammaV,veblenWith_zero]
    exact ⟨_,triple_forces hR,portable_triple hR,D.initial hR⟩
  | succ n ih =>
    rw [Nat.cast_succ] at g ⊢
    obtain ⟨F,H,B,f⟩ := ih ((lt_add_one _).le.trans g)
    have U := H.grow hR isNormal_gamma (flat R)
    rw [opow_zero] at U
    have Z := D.slot_two hR g
    exact ⟨_,U,portable_grow hR H.branch_zero (flat R) B (portable_flat R),
      ⟨_,⟨⟨_,f,D.slot_lt hR (lt_add_one _)⟩,Z⟩,le_rfl,rowOne_refl hR _⟩,
      rowOne_of_rowTwo hR Z⟩

#print axioms Phase.slot_mem
#print axioms Phase.slot_two
#print axioms Phase.initial
#print axioms Phase.finite_forcing

end
end LogicUnity.CrossRepo.WilkenInterval
