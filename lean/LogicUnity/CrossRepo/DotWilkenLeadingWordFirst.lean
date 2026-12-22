import LogicUnity.CrossRepo.DotWilkenMixedLeadingCell
import LogicUnity.CrossRepo.DotWilkenCubeOuterReadPrefix

namespace LogicUnity.CrossRepo.DotWilkenLeadingWordFirst
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1 admissible_epsilon native_kappa_gt_one on_grid)
open RnKappaIndex (laws)
open RnCarlsonRow2Recurrence RnCarlsonRecurrence RnKappaRecursion RnCarlsonIncompressible
open DotWilkenHeight AnswerCoreFirstChainThreshold
open DotWilkenAckermannEndpointRaw (ackExp pre_ack_grid_wall_bound)
open DotWilkenAckermannEndpointExact (ackQ)
open DotWilkenMixedLeadingGeometry DotWilkenMixedLeadingRead DotWilkenMixedLeadingBound
open DotWilkenBridgeNativeCellFold (in_bar_lower bar_bounds)
open DotWilkenBridgeGridCoordinates
open DotWilkenBridgeDiagonalCapRaw (diagonalExp)
open DotWilkenCompositeCoefficientStep (grid_residual_bound)
open DotWilkenBridgeMixedRoomWall (positive_last_exponent_divisibility)
open DotWilkenBridgeNativeMarkedGate DotWilkenBridgeRankedCapWidth
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeRankedCapPressure (SeedRank seeded_rank_read_inside_any_grid_cell)
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord
open DotWilkenSuccessorOuterWide DotWilkenCompositeCoefficientWord
open DotWilkenBridgeMixedCapGeometry
open DotWilkenBridgeEpsilonHullMarkers
noncomputable section
set_option maxHeartbeats 8000000

theorem leading_mark_reads_from_diagonal {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k ξ s p t u q η start : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (K2 : (2:O) ≤ k) (C : k < a) (Cut : ackQ a ≤ muVal R a)
    (Small : muVal R a < (ω:O)^headExp a k) (Q : ξ ≤ muVal R a) (W : q ≤ lhVal a)
    (EA : η < a) (D0 : nuVal R a ξ+a*diagonalExp a ≤ s) (Start : nuVal R a ξ+a*headExp a start ≤ s)
    (SP : s < p) (PT : p < t) (TU : t < u) (UQ : u ≤ q)
    (RP : R 2 (nuVal R a ξ) p) (RT : R 2 (nuVal R a ξ) t) (RU : R 2 (nuVal R a ξ) u) (RQ : R 1 p q)
    {Y : Finset O} {f : O→O} (Seed : SeedMap R Y f)
    (Bounds : ∀ y∈Y,u < f y ∧ f y ≤ q) (Rank : SeedRank R Y (lhVal η)) :
    ∃ β,start < β ∧ β < k ∧ (ω:O)^η∣β ∧ p=nuVal R a ξ+a*headExp a β := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have VD := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have KP := (native_kappa_gt_one hR AA E).pos
  let v := nuVal R a ξ
  have PB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RP
  have TB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RT
  have UB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RU
  obtain ⟨i,I⟩ := on_grid KP VD PB.2 (in_bar_lower PB.1)
  obtain ⟨j,J⟩ := on_grid KP VD TB.2 (in_bar_lower TB.1)
  obtain ⟨l,Z⟩ := on_grid KP VD UB.2 (in_bar_lower UB.1)
  have Ii : p=v+a*i := I.trans (by rw [K])
  have Zi : u=v+a*l := Z.trans (by rw [K])
  have PI : headExp a start < i := (mul_lt_mul_iff_right₀ a1.pos).1
    ((add_lt_add_iff_left _).1 (Start.trans_lt (SP.trans_eq Ii)))
  have IJ : i < j := (mul_lt_mul_iff_right₀ KP).1
    ((add_lt_add_iff_left _).1 (I.symm.trans_lt (PT.trans_eq J)))
  have JL : j < l := (mul_lt_mul_iff_right₀ KP).1
    ((add_lt_add_iff_left _).1 (J.symm.trans_lt (TU.trans_eq Z)))
  have IL : i+2 ≤ l := by
    rw [show (2:O)=1+1 by norm_num,←add_assoc]
    exact (add_le_add_left (add_one_le_of_lt IJ) 1).trans (add_one_le_of_lt JL)
  have Dg : diagonalExp a < i := (mul_lt_mul_iff_right₀ a1.pos).1
    ((add_lt_add_iff_left _).1 (D0.trans_lt (SP.trans_eq Ii)))
  have Bp : 0 < diagonalExp a := by
    unfold diagonalExp DotWilkenBridgeRankedCapRaw.cutExp
    exact (mul_pos a1.pos omega0_pos).trans_le le_self_add
  have IP : 0 < i := Bp.trans Dg
  have I1 := native_grid_before_head hR AH E K2 C Cut Small Q PB.1 I
  have H : v+a*(i+2) ≤ u := ((add_le_add_iff_left _).2 (mul_le_mul_right IL a)).trans_eq Zi.symm
  have BH : v+a*(i+2)∈blockJBar R a ξ := bar_bounds UB.1 le_self_add H
  have HC : R 1 (v+a*i) (v+a*(i+2)) := by
    rw [←Ii]
    exact (laws hR).between RQ (((add_le_add_iff_left _).2 (mul_le_mul_right le_self_add a)).trans_eq' Ii.symm)
      (H.trans UQ)
  have I0 : ackExp a ≤ i := by
    by_contra! L
    have GB : v+kappaVal R a*(i+2)+kappaVal R 0∈blockJBar R a ξ := by
      rw [K,kappaVal_zero hR,add_zero]; exact BH
    have M := (native_grid_to_residual hR AA E Q (i:=i) (j:=i+2) IP
      (kappaVal_strictMono hR a1.pos AA) GB).1.1
    rw [kIndex_kappaVal hR (a1.pos.trans AA),kappaVal_zero hR,add_zero,add_zero,K] at M
    have Z := pre_ack_grid_wall_bound E Dg.le L _ (M HC)
    exact (show ¬a*(i+2) < a*(i+1+1) by
      rw [add_assoc,show (1:O)+1=2 by norm_num]; exact lt_irrefl _) Z
  have UB' : i < headExp a a := I1.trans ((isNormal_mul_right (mul_pos a1.pos a1.pos)).strictMono C)
  obtain ⟨β,BP,BA,Bi⟩ := (native_two_crossing_iff hR AH E I0 UB' Q BH).1 HC
  have F := (isNormal_mul_right (mul_pos a1.pos a1.pos)).strictMono
  have B0 : start < β := F.lt_iff_lt.1 (PI.trans_eq Bi)
  have BC : β < k := F.lt_iff_lt.1 (Bi.symm.trans_lt I1)
  have ρA := (Wilken2021.logend_le_self β).trans_lt BA
  have Stop (z : O) (H : rel1 a (a*i) z) : z ≤ a*l+logend β := by
    have T := (raw_head_grid E BP BA).2.2.2 (Bi ▸ H)
    rw [←Bi] at T
    have N : a*i+a*2 ≤ a*l := by
      rw [←mul_add]
      exact mul_le_mul_right IL a
    exact T.trans (by rw [←add_assoc]; exact add_le_add_left N _)
  have QR := grid_residual_bound hR AA E Q IP ρA W (PT.trans TU).le UQ I Z RU RQ Stop
  have B1 := (lhVal_lt_kappaVal_of_lt hR ρA AA).trans_eq K
  have N := seeded_rank_read_inside_any_grid_cell hR AA E K UB.2 UQ (QR.trans_lt B1) Seed Bounds Rank
  have Lη : η ≤ logend β := le_of_not_gt fun H=>(lhVal_strictMono H (EA.trans AA)).not_ge (N.trans QR)
  exact ⟨β,B0,BC,(positive_last_exponent_divisibility BP).2 Lη,Ii.trans (congrArg (fun x=>v+a*x) Bi)⟩

#print axioms leading_mark_reads_from_diagonal
end
end LogicUnity.CrossRepo.DotWilkenLeadingWordFirst
