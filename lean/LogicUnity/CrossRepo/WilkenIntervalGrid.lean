import LogicUnity.CrossRepo.WilkenIntervalGridOnly

/-!
# Normal grids and continuity of the carried wall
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

/-- A normal list of row-two targets in a single admitted block.
At limit positions the root is the only strict row-two predecessor. -/
structure Grid (R : Rows) (a m η : O) (f : O → O) : Prop where
  answer : a < A
  eps : IsEps a
  adm : m ≤ muVal R a
  normal : IsNormal f
  edges : ∀ t ≤ η, R 2 (nuVal R a m) (f t)
  only : ∀ t ≤ η, IsSuccLimit t → ∀ x < f t, R 2 x (f t) → x = nuVal R a m

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a m η t s j : O} {f : O → O}
include hR

theorem Grid.dvd (D : Grid R a m η f) (u : t ≤ η) : kappaVal R a ∣ f t := by
  obtain ⟨p,i⟩ := admissible_epsilon D.eps
  exact ((rowTwo_nuVal_iff_mem_bar_dvd hR p D.answer i D.adm).1 (D.edges _ u)).2

theorem Grid.bounds (D : Grid R a m η f) (u : t ≤ η) :
    kappaVal R a ≤ f t ∧ f t ≤ lhVal a := by
  obtain ⟨p,i⟩ := admissible_epsilon D.eps
  have B := ((rowTwo_nuVal_iff_mem_bar_dvd hR p D.answer i D.adm).1 (D.edges _ u)).1
  exact (mem_compI_iff_exists_blockJBar hR p D.answer i).2 ⟨m,D.adm,B⟩

theorem Grid.reach (D : Grid R a m η f) (u : t ≤ η)
    (H : R 1 (f t) (f t+j)) : f t+j ≤ lhVal a := by
  have B := D.bounds hR u
  have J := (kappaVal_spec hR D.answer).2.1
  exact J.2 ((laws hR).trans ((laws hR).between J.1 B.1 B.2) H)

theorem Grid.space (D : Grid R a m η f) (d : s < t) (u : t ≤ η)
    (l : j < a) : f s + lhVal j < f t := by
  obtain ⟨b,e⟩ := D.dvd hR (d.le.trans u)
  obtain ⟨c,g⟩ := D.dvd hR u
  have h := D.normal.strictMono d
  rw [e,g] at h ⊢
  have B := (mul_lt_mul_iff_right₀ (native_kappa_gt_one hR D.answer D.eps).pos).1 h
  have L := (add_lt_add_iff_left (kappaVal R a*b)).2 (lhVal_lt_kappaVal_of_lt hR l D.answer)
  rw [← mul_add_one] at L
  exact L.trans_le (mul_le_mul_right (Order.add_one_le_of_lt B) _)

theorem Grid.limit (D : Grid R a m η f) (u : t ≤ η) (g : j < a) (L : IsSuccLimit j)
    (ih : ∀ i < j, R 1 (f t) (f t + lhVal i)) :
    R 1 (f t) (f t + lhVal j) := by
  have jA := g.trans D.answer
  have k := (lhVal_lt_kappaVal_of_lt hR g D.answer).le
  obtain ⟨q,e⟩ := D.dvd hR u
  let b := f t
  have hkj_pos := L.pos.trans_le (le_kappaVal hR jA)
  have hR1_b_kj : R 1 b (b + kappaVal R j) := by
    refine rows1_closed hR le_self_add ?_
    intro z hzlt
    by_cases hzb : b ≤ z
    · have hsub_lt : z - b < kappaVal R j :=
        (add_lt_add_iff_left b).1 (by rwa [Ordinal.add_sub_cancel_of_le hzb])
      have ht' : kIndex (z - b) < j := (lt_kappaVal_iff_kIndex_lt hR jA).1 hsub_lt
      have ht1 : kIndex (z - b) + 1 < j := L.add_one_lt ht'
      have hmem := (kIndex_eq_iff_mem_compI hR (ht'.trans jA)).1 rfl
      have hlt1 : z - b < lhVal (kIndex (z - b) + 1) := by
        rw [lhVal_succ_eq hR (ht1.trans jA)]
        exact Order.lt_add_one_iff.2 hmem.2
      have hR1_step := ih _ ht1
      have hz_lt : z < b + lhVal (kIndex (z - b) + 1) := by
        calc z = b + (z - b) := (Ordinal.add_sub_cancel_of_le hzb).symm
          _ < b + lhVal (kIndex (z - b) + 1) := (add_lt_add_iff_left b).2 hlt1
      have hlt_kj : b + lhVal (kIndex (z - b) + 1) < b + kappaVal R j :=
        (add_lt_add_iff_left b).2 (lhVal_lt_kappaVal_of_lt hR ht1 jA)
      exact ⟨b + lhVal (kIndex (z - b) + 1), hz_lt, hlt_kj, hR1_step⟩
    · have hzb' : z < b := not_le.1 hzb
      exact ⟨b, hzb', lt_add_of_pos_right b hkj_pos, (laws hR).refl b⟩
  have Z := Shift.kcell hR D.eps D.answer q k
  rw [← e] at Z
  exact (laws hR).trans hR1_b_kj
    ((Z hkj_pos (kappaVal_le_lhVal hR jA) le_rfl).1 (kappaVal_spec hR jA).2.1.1)

#print axioms Grid.space
#print axioms Grid.reach
#print axioms Grid.limit

end
end LogicUnity.CrossRepo.WilkenInterval
