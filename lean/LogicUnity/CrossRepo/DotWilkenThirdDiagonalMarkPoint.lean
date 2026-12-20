import LogicUnity.CrossRepo.DotWilkenThirdDiagonalFinite
import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalFan
import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalRealize
import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapCNF
import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapPacket
import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapNormalize
import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapDivisibility
import LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls

namespace LogicUnity.CrossRepo.DotWilkenThirdDiagonalMarkPoint
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy DotWilkenThirdDiagonalGrid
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
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero secOmegaSucc_eps secOmegaSucc_lt_svo)
open WilkenBridgeAllEpsBelowBHOWalls (all_eps_below_BHO_wall_grid_dichotomy)
open DotWilkenBridgePostDiagonalComparison (postLandmark)
open DotWilkenBridgePostDiagonalEarly (positive_post_mode_cannot_occur_at_or_before_diagonal)
open WilkenBridgePostDiagonalTransfiniteWalls
open private omega_lt_svo from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
noncomputable section
set_option maxHeartbeats 9000000
theorem band_mixed_point_bar_and_reach {R : Rows} {n : ℕ} (hR : presents (· ≤ 2) false R)
    {a Δ c β : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (W : ω ≤ Δ) (B : Δ < a)
    (C : c + (ω : O) ^ β ≤ Δ) (Q : bandMode n a Δ ≤ muVal R a) :
    let q := bandMode n a Δ
    let p := nuVal R a q + a*(edge a (n+1)+(c+(ω:O)^β))
    let e := p + lhVal β
    e ∈ blockJBar R a q ∧ R 1 p e ∧ (q < muVal R a → e < lhVal a) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  let δ := c + (ω : O) ^ β
  let q := bandMode n a Δ
  let v := nuVal R a q
  let p := v + a*(edge a (n+1)+δ)
  let g := p + kappaVal R β
  let e := p + lhVal β
  change e ∈ blockJBar R a q ∧ R 1 p e ∧ (q < muVal R a → e < lhVal a)
  have DA : δ < a := C.trans_lt B
  have EA : β < a := ((Ordinal.right_le_opow β one_lt_omega0).trans le_add_self).trans_lt DA
  have VX := nuVal_mem_nuSet hR a1 AA ai Q
  have va : a ≤ v := K.symm.trans_le VX.1.1
  have Rr := (lhVal_lt_kappaVal_of_lt hR EA AA).trans_eq K
  have pa : a ∣ p := dvd_add (K ▸ VX.2.1) (dvd_mul_right a ((edge a (n+1)+δ)))
  have GE : g ≤ e := (add_le_add_iff_left _).2 (kappaVal_le_lhVal hR (EA.trans AA))
  have PE : p ≤ e := le_self_add
  have RK : kappaVal R β < kappaVal R a := kappaVal_strictMono hR EA AA
  have scale : a*(edge a (n+1)+δ) ≤ a*(edge a (n+1)+Δ) :=
    mul_le_mul_right ((add_le_add_iff_left _).2 C) a
  have Next : e < v + a * (bandExp n a Δ + 1) := by
    have S : e < p + a := (add_lt_add_iff_left _).2 Rr
    have T : p + a = v + a * ((edge a (n+1)+δ) + 1) := by
      rw [show p = v + a * (edge a (n+1)+δ) from rfl, add_assoc, ← mul_add_one]
    rw [bandExp,modeExp,if_neg W.not_gt]
    exact (S.trans_eq T).trans_le ((add_le_add_iff_left _).2 (mul_le_mul_right
      (add_le_add_left ((add_le_add_iff_left _).2 C) 1) a))
  have Nonterm (I : q < muVal R a) : e < nuVal R a (q + 1) := by
    have U := nuWidth_endpoint hR AA E I
    rw [bandWidth hR AA E B I, K] at U
    exact Next.trans_eq U
  have Low : v ≤ e := le_self_add.trans PE
  have cLt : c < a := (lt_add_of_pos_right c (opow_pos β omega0_pos)).trans DA
  have Tail (P : 0 < β) :
      relKappa a (a*(edge a (n+1)+δ))=a*(edge a (n+1)+δ) ∧
        relativeWallIndex a (a*(edge a (n+1)+δ))=a*(edge a (n+1)+δ)+β ∧
        ReachWall (rel1 a) (a*(edge a (n+1)+δ)) (a*(edge a (n+1)+δ)+β) := by
    let r := a*((n+1:ℕ):O)
    have Eq : (r+c)+(ω:O)^β=r+δ := by rw [add_assoc]
    have H := principal_tail_after_wide_grid E P EA
      (Eq.trans_lt (offset_lt_next (base_mul_lt E (n+1)) DA))
      (tail_wall_le E (base_mul_lt E (n+1)) (edge_bound E (n+1)) c cLt)
    dsimp only at H
    rw [Eq] at H
    simpa only [r,cutGrid,←edge_tail] using H
  have TerminalRel (I : q = muVal R a) : a*(edge a (n+1)+δ) + β ≤ lowerChart R a v (lhVal a) := by
    have L := (bandBounds hR AA E B I.symm).1
    rw [bandExp,modeExp,if_neg W.not_gt] at L
    have L0 : a*(edge a (n+1)+Δ)≤lowerChart R a v (lhVal a) := by
      simpa only [v,q,bandMode,bandExp,modeExp,if_neg W.not_gt,terminalCap] using L
    rcases eq_zero_or_pos β with Z | P
    · simpa only [Z, add_zero] using scale.trans L0
    rcases C.lt_or_eq with U | U
    · have V : a*(edge a (n+1)+δ)+β<a*(edge a (n+1)+(δ+1)) := by
        rw [←add_assoc (edge a (n+1)) δ 1,mul_add_one]
        exact (add_lt_add_iff_left _).2 EA
      exact V.le.trans ((mul_le_mul_right ((add_le_add_iff_left _).2 (add_one_le_of_lt U)) a).trans L0)
    · have DLim : IsSuccLimit Δ := by
        rw [← U]
        exact Ordinal.isSuccLimit_add _ (RnCarlsonRecurrence.isSuccLimit_omega0_opow P)
      obtain ⟨wall, w0, LB, _⟩ := terminal_limit_root_wall hR AA E
        (isSuccLimit_add _ DLim) (show (ω:O)^(edge a (n+1)+Δ)=muVal R a from by
          simpa only [q,bandMode,bandExp,modeExp,if_neg W.not_gt] using I)
      change wall = relativeWallIndex a (a*(edge a (n+1)+Δ)) at w0
      have LB0 : wall ≤ lowerChart R a v (lhVal a) := by
        simpa only [v,q,bandMode,bandExp,modeExp,if_neg W.not_gt,terminalCap] using LB
      rw [← U, (Tail P).2.1] at w0
      exact w0.symm.trans_le LB0
  have Terminal_g (I : q = muVal R a) : g ≤ lhVal a := by
    have LL := (chart_adjunction hR AA E VX.1.2).2 (TerminalRel I)
    rw [lift_mul_add EA, K] at LL
    exact LL
  have Ag : g ∈ blockJBar R a q := by
    unfold blockJBar
    rcases Q.lt_or_eq with I | I
    · rw [if_pos I]
      exact ⟨le_self_add.trans le_self_add, GE.trans_lt (Nonterm I)⟩
    · rw [if_neg I.not_lt]
      exact ⟨le_self_add.trans le_self_add, Terminal_g I⟩
  have Gr : R 1 g e := by
    rcases eq_zero_or_pos β with Z | HP
    · have Gh : g = p := by simp [g, Z, kappaVal_zero hR]
      have Eh : e = p := by simp [e,Z,lhVal_zero]
      rw [Gh, Eh]
      exact (laws hR).refl _
    obtain ⟨j, J⟩ := pa
    have X := (kappaVal_spec hR (EA.trans AA)).2.1.1
    change R 1 (p + kappaVal R β) (p + lhVal β)
    rw [J]
    simpa only [K] using (smallInterval_recurrence hR a1 AA ai j _ _
      (HP.trans_le (le_kappaVal hR (EA.trans AA))) (kappaVal_le_lhVal hR (EA.trans AA))
      (Rr.le.trans_eq K.symm)).1.2 X
  have Pg : R 1 p g := by
    rcases eq_zero_or_pos β with Z | HP
    · have Gh : g = p := by simp [g, Z, kappaVal_zero hR]
      rw [Gh]
      exact (laws hR).refl _
    have G' : v + kappaVal R a * (edge a (n+1)+δ) + kappaVal R β ∈ blockJBar R a q := by
      rw [K]; exact Ag
    have T := (native_grid_to_residual hR AA E Q (i := (edge a (n+1)+δ))
      (zero_le.trans_lt (lt_add_of_pos_right _ (lt_add_of_pos_right c (opow_pos β omega0_pos)).bot_lt)) RK G').1.2
    rw [kIndex_kappaVal hR (EA.trans AA)] at T
    change R 1 (v + a * (edge a (n+1)+δ)) (v + a * (edge a (n+1)+δ) + kappaVal R β)
    simpa only [K] using T (Tail HP).2.2.1
  refine ⟨?_, (laws hR).trans Pg Gr, fun I => (Nonterm I).trans_le
    (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt I)).1.2⟩
  unfold blockJBar
  rcases Q.lt_or_eq with I | I
  · rw [if_pos I]
    exact ⟨Low, Nonterm I⟩
  · rw [if_neg I.not_lt]
    have R0 := (kappaVal_spec hR AA).2.1.1
    rw [K] at R0
    have T := (laws hR).between R0 (va.trans (le_self_add.trans le_self_add)) (Terminal_g I)
    exact ⟨Low, (kappaVal_spec hR AA).2.1.2 (K.symm ▸ (laws hR).trans T Gr)⟩


#print axioms band_mixed_point_bar_and_reach
end
end LogicUnity.CrossRepo.DotWilkenThirdDiagonalMarkPoint
