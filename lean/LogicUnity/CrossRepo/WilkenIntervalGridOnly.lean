import LogicUnity.CrossRepo.WilkenIntervalGridPull

/-!
# The only row-two predecessor at a relative minimum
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

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a m δ b v j : O}
include hR

theorem grid_only (L : a < A) (E : IsEps a) (M : m ≤ muVal R a)
    (B : cutGrid R a m δ ∈ blockJBar R a m)
    (h : Min1 (rel1 a) (a*δ)) :
    ∀ x < cutGrid R a m δ, R 2 x (cutGrid R a m δ) → x = nuVal R a m := by
  obtain ⟨p,i⟩ := admissible_epsilon E
  have N := nuVal_mem_nuSet hR p L i M
  have Z := rowTwo_nuVal_iff_mem_bar_dvd hR p L i M (x:=cutGrid R a m δ)
  have C : R 2 (nuVal R a m) (cutGrid R a m δ) :=
    Z.2 ⟨B,dvd_add N.2.1 (dvd_mul_right _ _)⟩
  intro x g r
  rcases lt_trichotomy x (nuVal R a m) with l|e|l
  · have U := row_succ_respects (i:=1) hR one_pos (by decide) (by decide) l.le r (rows2_rows1 hR C)
    exact (N.2.2 _ l U).elim
  · exact e
  have U := row_succ_respects (i:=1) hR one_pos (by decide) (by decide) l.le C (rows2_rows1 hR r)
  have kp := (native_kappa_gt_one hR L E).pos
  have dx := ((rowTwo_nuVal_iff_mem_bar_dvd hR p L i M).1 U).2
  obtain ⟨q,rfl⟩ := on_grid kp N.2.1 dx l.le
  have qp : 0 < q := pos_iff_ne_zero.2 fun d => l.ne (by rw [d,mul_zero,add_zero])
  have u := (mul_lt_mul_iff_right₀ kp).1 ((add_lt_add_iff_left _).1 g)
  have T := native_grid_to_residual hR L E M (i:=q) (j:=δ) (s:=0) qp kp
    (by simpa only [add_zero,cutGrid] using B)
  have P := T.1.1 (by simpa only [add_zero,cutGrid] using rows2_rows1 hR r)
  rw [RnCarlsonIncompressible.kIndex_zero,add_zero] at P
  exact (h _ (mul_lt_mul_of_pos_left u p.pos) P).elim

theorem grid_succ (L : a < A) (E : IsEps a) (M : m ≤ muVal R a)
    (p : 0 < b) (hvb : R 2 (nuVal R a m) b)
    (only : ∀ x < b, R 2 x b → x = nuVal R a m)
    (jk : j < kappaVal R a) (reach : R 1 b (b+j))
    (cof : ∀ x < b, ∃ u, x < u ∧ u + j < b ∧ R 2 (nuVal R a m) u ∧ R 1 u (u+j))
    (bc : b+j+1 < coreBound) : R 1 b (b+j+1) := by
  obtain ⟨u,i⟩ := admissible_epsilon E
  have dv : ∀ y, R 2 (nuVal R a m) y → kappaVal R a ∣ y :=
    fun _ r => ((rowTwo_nuVal_iff_mem_bar_dvd hR u L i M).1 r).2
  have hle : b ≤ b+j+1 := le_self_add.trans le_self_add
  refine ((RnCoreConverse313.clauses hR bc _).1).2 ⟨hle,?_⟩
  exact (DotWilkenHeightPure.pull_one_first hle).1
    (nativePull_iff.1 (grid_pull hR L E p hvb only dv jk reach cof))

#print axioms grid_only
#print axioms grid_succ

end
end LogicUnity.CrossRepo.WilkenInterval
