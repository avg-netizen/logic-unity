import LogicUnity.CrossRepo.WilkenIntervalPhaseCarry

/-!
# Carrying both final exponents at the shifted phase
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

abbrev phaseEnd (R : Rows) (a η : O) := crest R a (1+η) + lhVal (logend η)

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a η j : O}
include hR

theorem Phase.carry_step (D : Phase R a (1+η)) (l : j+1 < a)
    (V : phaseEnd R a η + lhVal j ≤ lhVal a)
    (C : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Phase R b (1+η) ∧ j < b ∧
      phaseEnd R b η + lhVal j ≤ lhVal b) :
    phaseEnd R a η + lhVal (j+1) ≤ lhVal a := by
  rw [phaseEnd,lhVal_succ_eq hR (l.trans D.answer),add_assoc,← add_assoc (lhVal (logend η))]
  rw [phaseEnd,add_assoc] at V
  have H := room_of_wall hR D.answer D.eps D.small D.adm
    (D.sum_lt hR ((lt_add_one j).trans l)) V
  apply wall_of_room hR D.answer D.eps D.adm
  apply higher_room_succ_of_cofinal hR D.answer D.eps D.pos D.small (D.k hR) D.adm H
  intro z g
  obtain ⟨b,u,v,B,h,J⟩ := C z g
  rw [phaseEnd,add_assoc] at J
  exact ⟨b,u,v,B.eps,B.adm,room_of_wall hR B.answer B.eps B.small B.adm (B.sum_lt hR h) J⟩

theorem Phase.carry_limit (D : Phase R a (1+η)) (l : j < a) (L : IsSuccLimit j)
    (G : ∀ i < j, phaseEnd R a η + lhVal i ≤ lhVal a) :
    phaseEnd R a η + lhVal j ≤ lhVal a := by
  have h := l.trans D.answer
  have reach : phaseEnd R a η + kappaVal R j ≤ lhVal a := by
    by_contra! g
    let y := lhVal a - phaseEnd R a η
    have E : phaseEnd R a η + y = lhVal a := Ordinal.add_sub_cancel_of_le (D.first_tail hR)
    have U := (add_lt_add_iff_left _).1 (E.trans_lt g)
    have I := (lt_kappaVal_iff_kIndex_lt hR h).1 U
    have K := L.add_one_lt I
    have M := (kIndex_eq_iff_mem_compI hR (I.trans h)).1 rfl
    have Y : y < lhVal (kIndex y + 1) := by
      rw [lhVal_succ_eq hR (K.trans h)]
      exact Order.lt_add_one_iff.2 M.2
    exact ((add_lt_add_iff_left (phaseEnd R a η)).2 Y).not_ge ((G _ K).trans_eq E.symm)
  have Z := D.shift_end hR l
  have J := (Z (L.pos.trans_le (le_kappaVal hR h)) (kappaVal_le_lhVal hR h) le_rfl).1
    (kappaVal_spec hR h).2.1.1
  have A := kappaVal_spec hR D.answer
  have F := (laws hR).between A.2.1.1 ((D.root hR).1.trans (le_self_add.trans (le_self_add.trans le_self_add))) reach
  exact A.2.1.2 ((laws hR).trans F J)

theorem phase_carry_dvd (η : O) :
    ∀ j t : O, 0 < t → t < gammaV η t → Phase R (gammaV η t) (1+η) → (ω : O)^j ∣ t →
      phaseEnd R (gammaV η t) η + lhVal j ≤ lhVal (gammaV η t) := by
  intro j
  induction j using Ordinal.limitRecOn with
  | zero =>
    intro t _ _ D _
    rw [lhVal_zero,add_zero]
    exact D.first_tail hR
  | add_one j ih =>
    intro t p l D d
    have J := ((right_le_opow (j+1) one_lt_omega0).trans (dvd_pos_le p d)).trans_lt l
    have M := dvd_trans (opow_dvd_opow_of_le (lt_add_one j).le) d
    refine D.carry_step hR J (ih _ p l D M) ?_
    intro z h
    obtain ⟨b,q,B,G,H,m⟩ := cofinal_proper (gammaV_normal η) p l (max_lt (max_lt h D.small)
      ((lt_add_one j).trans J)) d
    have U := (gammaV_normal η).strictMono B
    have W := (le_max_left _ _).trans_lt H
    have P := gammaV_phase hR (η:=η) (i:=b) (le_add_self.trans_lt ((le_max_right _ _).trans_lt W)) (U.le.trans D.sector)
    exact ⟨_,(le_max_left _ _).trans_lt W,U,P,(le_max_right _ _).trans_lt H,ih b q G P m⟩
  | limit j L ih =>
    intro t p l D d
    have J := ((right_le_opow j one_lt_omega0).trans (dvd_pos_le p d)).trans_lt l
    exact D.carry_limit hR J L fun i g =>
      ih i g t p l D (dvd_trans (opow_dvd_opow_of_le g.le) d)

theorem Phase.carry_lower {i : O} (D : Phase R (gammaV η i) (1+η)) (p : i < gammaV η i) :
    phaseEnd R (gammaV η i) η + lhVal (logend i) ≤ lhVal (gammaV η i) := by
  rcases (zero_le : 0 ≤ i).eq_or_lt with e|l
  · subst i
    rw [logend_zero,lhVal_zero,add_zero]
    exact D.first_tail hR
  exact phase_carry_dvd hR η _ _ l p D (opow_logend_dvd l.ne')

#print axioms Phase.carry_step
#print axioms Phase.carry_limit
#print axioms phase_carry_dvd
#print axioms Phase.carry_lower

end
end LogicUnity.CrossRepo.WilkenInterval
