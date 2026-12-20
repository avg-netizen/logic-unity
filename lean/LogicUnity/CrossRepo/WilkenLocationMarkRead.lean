import LogicUnity.CrossRepo.WilkenLocationMarkBound

/-!
# Mark the last grid point in a realized post-diagonal word

This refines the word realization in `WilkenBridgePostDiagonalTransfiniteHosts`.
-/

namespace LogicUnity.CrossRepo.WilkenLocation
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence RnCarlson2016Part1Sec2
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeGridCoordinates DotWilkenBridgeLimitWeakNormalize
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalFan
open DotWilkenBridgePostDiagonalRealize DotWilkenBridgePostDiagonalTransfinite
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapDivisibility
open DotWilkenBridgeMixedCapNormalize DotWilkenBridgeMixedCapRealize DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapCNF
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open AnswerCoreFirstChainThreshold
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open WilkenBridgePostDiagonalTransfiniteHosts
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open DotWilkenBridgeStackedRoofGeometry (Cell)
open DotWilkenBridgeStackedRoofSyntax (Head RoofPredicate Transports)
open DotWilkenBridgeMixedAnchorTemplate DotWilkenBridgeVariableRoofGeometry
open DotWilkenBridgeAfterRestartAnchor DotWilkenBridgeWideSeedFamily
open DotWilkenBridgeLimitWeakPhaseAnchor
open RnCanonicalValueLimit
open RnDepthTwo (Ex)
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
noncomputable section
set_option maxHeartbeats 6000000

theorem actual_post_mark_read {R : Rows} (hR : presents (· ≤ 2) false R)
    {a Δ : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (W : ω ≤ Δ) (B : Δ < a)
    (Q : postMixedIndex a Δ ≤ muVal R a)
    {u : Tag} {w : List Tag} {c s : O} (C : c + wordValue (u :: w) = Δ)
    (S : s < nuVal R a (postMixedIndex a Δ) + cutGrid a (a + (c + (ω : O) ^ u.1)))
    (Seeds : ∀ t ∈ u :: w, ∀ y ∈ t.2, 0 < y ∧ y ≤ lhVal t.1) :
    MarkRead R (nuVal R a (postMixedIndex a Δ)) (nuVal R a (postMixedIndex a Δ)+cutGrid a (a+Δ)) (u :: w) s
      (postMixedPoint R a (postMixedIndex a Δ) Δ (lastRank (u :: w))) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  let q := postMixedIndex a Δ
  let v := nuVal R a q
  have VV := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Vd : a ∣ v := K ▸ VV
  induction w generalizing u c s with
  | nil =>
    have F : c + (ω : O) ^ u.1 = Δ := by simpa only [wordValue, add_zero] using C
    have T := post_mixed_point_bar_and_reach hR AH E W B F.le Q
    let p := v + cutGrid a (a + (c + (ω : O) ^ u.1))
    let t := postMixedPoint R a q (c + (ω : O) ^ u.1) u.1
    have Pt : p ≤ t := le_self_add
    have Prev : v ≤ p := le_self_add
    have d : a ∣ p := dvd_add Vd (dvd_mul_right a _)
    have H : lhVal u.1 < a := (lhVal_lt_kappaVal_of_lt hR
      (((Ordinal.right_le_opow u.1 one_lt_omega0).trans le_add_self).trans_lt (F.trans_lt B)) AA).trans_eq K
    change MarkRead R v (v+cutGrid a (a+Δ)) [u] s (postMixedPoint R a q Δ u.1)
    rw [← F]
    refine ⟨p, t, S, Pt, le_rfl, (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds T.1 Prev Pt, K.symm ▸ d⟩, T.2.1, ⟨(p + ·), ?_, ?_⟩, (fun _=>rfl), le_rfl⟩
    · exact shift_positive_seed_at_grid hR AA E K d
        (fun y U => ⟨(Seeds u (by simp) y U).1, (Seeds u (by simp) y U).2.trans_lt H⟩)
    · intro y U
      exact ⟨lt_add_of_pos_right _ (Seeds u (by simp) y U).1,
        (add_le_add_iff_left _).2 (Seeds u (by simp) y U).2⟩
  | cons t w IH =>
    let c' := c + (ω : O) ^ u.1
    have F : c' + wordValue (t :: w) = Δ := by simpa only [c', wordValue, add_assoc] using C
    have Fp : c' < Δ := (lt_add_of_pos_right _ (word_value_nonzero (List.cons_ne_nil _ _))).trans_eq F
    have Cu : u.1 < a := ((Ordinal.right_le_opow u.1 one_lt_omega0).trans le_add_self).trans_lt (Fp.trans B)
    let p := v + cutGrid a (a + c')
    let e := postMixedPoint R a q c' u.1
    have H : lhVal u.1 < a := (lhVal_lt_kappaVal_of_lt hR Cu AA).trans_eq K
    have Pt : p ≤ e := le_self_add
    have Pv : v ≤ p := le_self_add
    have T := post_mixed_point_bar_and_reach hR AH E W B Fp.le Q
    have d : a ∣ p := dvd_add Vd (dvd_mul_right a _)
    have Gap := post_mixed_point_lt_later_grid (R := R) (ξ := q) a1.pos H
      (lt_add_of_pos_right c' (opow_pos t.1 omega0_pos))
    have J := IH F Gap (fun z Z => Seeds z (List.mem_cons_of_mem _ Z))
    change MarkRead R v (v+cutGrid a (a+Δ)) (u :: t :: w) s (postMixedPoint R a q Δ (lastRank (t :: w)))
    refine ⟨p, e, S, Pt, Gap.le.trans ?_, (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds T.1 Pv Pt, K.symm ▸ d⟩, T.2.1, ⟨(p + ·), ?_, ?_⟩, (fun h=>(List.cons_ne_nil _ _ h).elim), J⟩
    · have QQ : c' + (ω : O) ^ t.1 ≤ Δ := by rw [← F, wordValue, ← add_assoc]; exact le_self_add
      have G' : cutGrid a (a + (c' + (ω : O) ^ t.1)) ≤ cutGrid a (a + Δ) :=
        mul_le_mul_right ((add_le_add_iff_left _).2 ((add_le_add_iff_left a).2 QQ)) a
      exact ((add_le_add_iff_left _).2 G').trans le_self_add
    · exact shift_positive_seed_at_grid hR AA E K d
        (fun y U => ⟨(Seeds u (by simp) y U).1, (Seeds u (by simp) y U).2.trans_lt H⟩)
    · intro y U
      exact ⟨lt_add_of_pos_right _ (Seeds u (by simp) y U).1,
        (add_le_add_iff_left _).2 (Seeds u (by simp) y U).2⟩

def ReadMark (R : Rows) (w : List Tag) (x p t : O) : Prop :=
  ∃ s, LaterGridCarry R x s ∧ MarkRead R x p w s t

theorem actual_read_mark {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    {u : Tag} {w : List Tag} (UP : 0 < u.1)
    (B : wordValue (u :: w) < a) (Q : postMixedIndex a (wordValue (u :: w)) ≤ muVal R a)
    (Seeds : ∀ t ∈ u :: w, ∀ y ∈ t.2, 0 < y ∧ y ≤ lhVal t.1) :
    let Δ := wordValue (u::w)
    let v := nuVal R a (postMixedIndex a Δ)
    ReadMark R (u::w) v (v+cutGrid a (a+Δ)) (postMixedCrest R a (u::w)) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have ap := a1.pos
  let Δ := wordValue (u :: w)
  let q := postMixedIndex a Δ
  let v := nuVal R a q
  let e := postMixedCrest R a (u :: w)
  have W := word_at_least_omega (w := w) UP
  obtain ⟨c, C⟩ := word_split_last (u := u) (w := w)
  have T := post_mixed_point_bar_and_reach hR AH E W B C.symm.le Q
  rw [← C] at T
  have EB : e ∈ blockJBar R a q := T.1
  let t0 := v + a * (diagonalExp a + 1)
  have t0_lt_first : t0 < v + cutGrid a (a + (0 + (ω : O) ^ u.1)) := by
    rw [zero_add, cutGrid, ← postMixedExp, postMixedExp_eq_diagonal_add]
    exact (add_lt_add_iff_left v).2 ((isNormal_mul_right ap).strictMono
      ((add_lt_add_iff_left (diagonalExp a)).2
        (one_lt_omega0.trans_le (by
          simpa only [opow_one] using (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 UP)))))
  have t0_le_e : t0 ≤ e := by
    have h1 : diagonalExp a + 1 ≤ postMixedExp a Δ := by
      rw [postMixedExp_eq_diagonal_add]
      exact (add_le_add_iff_left _).2 (one_lt_omega0.le.trans W)
    exact ((add_le_add_iff_left v).2 (mul_le_mul_right h1 a)).trans le_self_add
  have Bar0 : t0 ∈ blockJBar R a q := bar_bounds EB le_self_add t0_le_e
  have Carry := later_grid_carry_of_mem_bar hR AH E Q Bar0
  have CP : (0 : O) + wordValue (u :: w) = Δ := zero_add _
  exact ⟨t0,Carry,actual_post_mark_read hR AH E W B Q CP t0_lt_first Seeds⟩

#print axioms actual_post_mark_read
#print axioms actual_read_mark
end
end LogicUnity.CrossRepo.WilkenLocation
