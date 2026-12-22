import LogicUnity.CrossRepo.WilkenIntervalGammaOmega

/-!
# A cofinal copy at a grid point with one strict row-two predecessor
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

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a b v j : O}
include hR

/-- A cofinal sequence of shorter copies suffices if the only
strict row-two predecessor of b is the common source v. -/
theorem grid_pull (A : a < DotAnswerCoreWall.A) (E : IsEps a)
    (p : 0 < b) (hvb : R 2 v b)
    (only : ∀ x < b, R 2 x b → x = v)
    (dv : ∀ y, R 2 v y → kappaVal R a ∣ y)
    (jk : j < kappaVal R a) (reach : R 1 b (b+j))
    (cof : ∀ x < b, ∃ u, x < u ∧ u + j < b ∧ R 2 v u ∧ R 1 u (u+j)) :
    nativePull R b (b+j+1) (fun _ _ => True) := by
  intro X Y Xlt Yband
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let k := kappaVal R a
  have xl : X.sup id < b := (Finset.sup_lt_iff p).2 Xlt
  obtain ⟨b',xb',ub,hvb',reach'⟩ := cof _ xl
  have hX_lt_b' (x : O) (hx : x ∈ X) : x < b' :=
    (Finset.le_sup (f:=id) hx).trans_lt xb'
  have hkb := dv _ hvb
  obtain ⟨m,hb_mul⟩ := hkb
  obtain ⟨m',hb'_mul⟩ := dv _ hvb'
  change b = k*m at hb_mul
  change b' = k*m' at hb'_mul
  have Yspan (y : O) (hy : y ∈ Y) : y ≤ b+j := Order.lt_add_one_iff.1 (Yband y hy).2
  have Yrem (y : O) (hy : y ∈ Y) : y - b ≤ j :=
    (add_le_add_iff_left _).1 ((Ordinal.add_sub_cancel_of_le (Yband y hy).1).trans_le (Yspan y hy))
  have Yrem_lt (y : O) (hy : y ∈ Y) : y - b < k := (Yrem y hy).trans_lt jk
  have hR1_b_y (y : O) (hy : y ∈ Y) : R 1 b y :=
    (laws hR).between reach (Yband y hy).1 (Yspan y hy)
  have hR1_b'_y (y : O) (hy : y ∈ Y) : R 1 b' (b' + (y - b)) :=
    (laws hR).between reach' le_self_add ((add_le_add_iff_left _).2 (Yrem y hy))
  have hGy_lt_b (y : O) (hy : y ∈ Y) : b' + (y - b) < b :=
    ((add_le_add_iff_left _).2 (Yrem y hy)).trans_lt ub
  have edge (y : O) (hy : y ∈ Y) (Rvy : R 2 v y) : y - b = 0 := by
    by_contra H
    exact dvd_of_add_lt_cancel (pos_iff_ne_zero.2 H) (Yrem_lt y hy) (dv _ hvb)
      (by rw [Ordinal.add_sub_cancel_of_le (Yband y hy).1]; exact dv y Rvy)
  let G (x : O) : O := if x ∈ Y then b' + (x - b) else x
  have Glo (x : O) (hx : x ∈ X) : G x = x :=
    if_neg fun hy => (Xlt x hx).not_ge (Yband x hy).1
  have Ghi (y : O) (hy : y ∈ Y) : G y = b' + (y - b) := if_pos hy
  have hgc : IsCovering R (X ∪ Y) G := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy xy
      rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
      · simpa only [Glo x hx, Glo y hy] using xy
      · rw [Glo x hx, Ghi y hy]
        exact (hX_lt_b' x hx).trans_le le_self_add
      · exact ((Xlt y hy).not_ge ((Yband x hx).1.trans xy.le)).elim
      · rw [Ghi x hx, Ghi y hy]
        have hlt : x - b < y - b :=
          (add_lt_add_iff_left b).1 (by
            rwa [Ordinal.add_sub_cancel_of_le (Yband x hx).1,
              Ordinal.add_sub_cancel_of_le (Yband y hy).1])
        exact (add_lt_add_iff_left b').2 hlt
    · intro x hx y hy row
      rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
      · simpa only [Glo x hx, Glo y hy] using row
      · rw [Glo x hx, Ghi y hy]
        exact (laws hR).between row ((hX_lt_b' x hx).le.trans le_self_add) ((hGy_lt_b y hy).le.trans (Yband y hy).1)
      · exact ((Xlt y hy).not_ge ((Yband x hx).1.trans ((laws hR).le row))).elim
      · rw [Ghi x hx, Ghi y hy]
        rcases eq_zero_or_pos (x - b) with hxb0 | hxbp
        · rw [hxb0, add_zero]
          exact hR1_b'_y y hy
        · have hxy : x ≤ y := (laws hR).le row
          have hrx_le_ry : x - b ≤ y - b :=
            (add_le_add_iff_left b).1 (by
              rwa [Ordinal.add_sub_cancel_of_le (Yband x hx).1,
                Ordinal.add_sub_cancel_of_le (Yband y hy).1])
          have h1 : R 1 (k * m + (x - b)) (k * m + (y - b)) := by
            rwa [← hb_mul, Ordinal.add_sub_cancel_of_le (Yband x hx).1,
              Ordinal.add_sub_cancel_of_le (Yband y hy).1]
          have hmid : R 1 (x - b) (y - b) :=
            (smallInterval_recurrence hR a1 A ai m (x - b) (y - b)
              hxbp hrx_le_ry (Yrem_lt y hy).le).1.1 h1
          have h2 := (smallInterval_recurrence hR a1 A ai m' (x - b) (y - b)
            hxbp hrx_le_ry (Yrem_lt y hy).le).1.2 hmid
          rwa [← hb'_mul] at h2
    · intro x hx y hy row
      rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
      · simpa only [Glo x hx, Glo y hy] using row
      · rw [Glo x hx, Ghi y hy]
        have W := row_succ_respects (i:=1) hR one_pos (by decide) (by decide)
          (Xlt x hx).le row (hR1_b_y y hy)
        have e := only x (Xlt x hx) W
        rw [e,edge y hy (e ▸ row),add_zero]
        exact hvb'
      · exact ((Xlt y hy).not_ge ((Yband x hx).1.trans (rows_le hR (by decide) row))).elim
      · rw [Ghi x hx, Ghi y hy]
        rcases eq_zero_or_pos (x - b) with hxb0 | hxbp
        · have hxb : x = b := by
            rw [← Ordinal.add_sub_cancel_of_le (Yband x hx).1, hxb0, add_zero]
          have Q := rowTwo_trans hR hvb (hxb ▸ row : R 2 b y)
          rw [hxb0,edge y hy Q,add_zero]
          exact rows_refl hR (by decide) (by decide) b'
        · have hxy : x ≤ y := rows_le hR (by decide) row
          have hrx_le_ry : x - b ≤ y - b :=
            (add_le_add_iff_left b).1 (by
              rwa [Ordinal.add_sub_cancel_of_le (Yband x hx).1,
                Ordinal.add_sub_cancel_of_le (Yband y hy).1])
          have h2 : R 2 (k * m + (x - b)) (k * m + (y - b)) := by
            rwa [← hb_mul, Ordinal.add_sub_cancel_of_le (Yband x hx).1,
              Ordinal.add_sub_cancel_of_le (Yband y hy).1]
          have hmid : R 2 (x - b) (y - b) :=
            (smallInterval_recurrence hR a1 A ai m (x - b) (y - b)
              hxbp hrx_le_ry (Yrem_lt y hy).le).2.1 h2
          have h2' := (smallInterval_recurrence hR a1 A ai m' (x - b) (y - b)
            hxbp hrx_le_ry (Yrem_lt y hy).le).2.2 hmid
          rwa [← hb'_mul] at h2'
  refine ⟨G, ⟨hgc, fun x hx => Glo x hx⟩, ?_, ?_, fun _ _ => trivial⟩
  · intro x hx y hy
    rw [Ghi y hy]
    exact (hX_lt_b' x hx).trans_le le_self_add
  · intro y hy
    rw [Ghi y hy]
    exact hGy_lt_b y hy

#print axioms grid_pull

end
end LogicUnity.CrossRepo.WilkenInterval
