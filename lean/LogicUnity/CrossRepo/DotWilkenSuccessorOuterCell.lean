import LogicUnity.CrossRepo.DotWilkenSuccessorOuterGrid
import LogicUnity.CrossRepo.DotWilkenPostLimitVertexExact
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientCofinal
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
open DotWilkenLimitInnerCell DotWilkenPostLimitVertexExact
open DotWilkenArbitraryBandCaps DotWilkenArbitraryBandRoom DotWilkenArbitraryBandClimb DotWilkenArbitraryBandClosed DotWilkenCompositeCoefficientCell
open DotWilkenCompositeCoefficientWord
open DotWilkenMovingCoefficientDetector
open DotWilkenMovingCoefficientRead DotWilkenLimitDiagonalDetector
open DotWilkenMovingCoefficientCaps
open DotWilkenMovingCoefficientTail
open DotWilkenMovingCoefficientRaw
open DotWilkenBridgeRankedCapWidth
open DotWilkenLimitDiagonalRaw
open DotWilkenLimitDiagonal
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy
open DotAnswerCoreWall (on_grid native_kappa_gt_one)

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open RnKappaIndex (laws)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows_refl rows2_rows1)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullCharts
open DotWilkenBridgeEpsilonHullMarkers DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeMarkedGate DotWilkenBridgeAllNonterminalWidths DotWilkenBridgeTerminalGuardRebase
open DotWilkenBridgeEpsilonTowerEnvelope DotWilkenBridgeBarAssembly
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeFiniteStrictNative DotWilkenBridgeLimitStrictNative
open DotWilkenBridgeEpsilonHullOrdinalOps DotWilkenBridgeNativeRestartGrid
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeUniformRestartCore
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgePostDiagonalTransfinite
noncomputable section
set_option maxHeartbeats 12000000


open WilkenBridgePostDiagonalTransfiniteWalls
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open RnCarlson2016Part1Sec2
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeRankedCapPressure (SeedRank seeded_rank_read_inside_any_grid_cell)
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open RnCarlsonIncompressible DotWilkenBridgeGridCoordinates
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open RnKappaIndex (laws)

theorem arbResid_zero (c : O) : arbResid c 0=logend c := by
  unfold arbResid admOffset
  by_cases Z : logend c=0
  · rw [if_pos Z,modeExp,if_pos omega0_pos,zero_add,innerResid,if_neg one_ne_zero,Z]
    have H : logend ((ω:O)^(0:O))=0 := mu_log_pow 0
    simpa only [opow_zero] using H
  · rw [if_neg Z,innerResid,if_pos rfl]
theorem wide_outer_cell {R : Rows} (hR : presents (·≤2) false R)
    {a c δ r β ρ : O} (H : ArbHost c R δ a)
    (Base : lhVal (arbResid c δ)≤r) (Room : ArbRoom c R a δ r)
    (BP : 0<β) (BC : β≤c) (Eq : logend β=ρ) :
    let ξ := arbMode c a δ
    let v := nuVal R a ξ
    let p := limitCellHead R a ξ β
    let t := limitCellNext R a ξ β
    let e := limitCellEnd R a ξ β ρ
    p<t ∧ t≤e ∧ R 2 v p ∧ R 2 v t ∧ R 1 p e ∧
      e∈blockJBar R a ξ ∧ e≤arbCrest c R a δ+r := by
  obtain ⟨CP,CA,DA,AH,E,Q⟩ := H
  let ξ := arbMode c a δ
  let v := nuVal R a ξ
  let p := limitCellHead R a ξ β
  let t := limitCellNext R a ξ β
  let e := limitCellEnd R a ξ β ρ
  let k := kappaVal R ρ
  let d := movingExp a β
  have BA := BC.trans_lt CA
  have RA : ρ<a := Eq ▸ (Wilken2021.logend_le_self β).trans_lt BA
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have DV : a∣v := (congrArg (fun k=>k∣v) K).mp V.2.1
  have DT : a∣t := dvd_add DV (dvd_mul_right _ _)
  have RL : lhVal ρ<a := (lhVal_lt_kappaVal_of_lt hR RA AA).trans_eq K
  have RK : k<kappaVal R a := kappaVal_strictMono hR RA AA
  have TK : t+k≤e := (add_le_add_iff_left _).2 (kappaVal_le_lhVal hR (RA.trans AA))
  have PT : p<t := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono (lt_add_one d))
  have TE : t≤e := le_self_add
  have Raw : ReachWall (rel1 a) (a*d) (a*d+a+ρ) := by
    have R0 := (raw_moving_grid E BP BA).2.2
    rw [Eq] at R0
    exact R0
  have C0 : limitCellHead R a ξ c≤arbCrest c R a δ := by
    exact (add_le_add_iff_left _).2 (mul_le_mul_right le_self_add _)
  have Eb : e≤arbCrest c R a δ+r := by
    rcases BC.lt_or_eq with B|B
    · exact (limit_cell_below_later hR AH E RA B).le.trans (C0.trans le_self_add)
    · change limitCellEnd R a ξ β ρ≤_
      rw [B]
      rcases eq_zero_or_pos δ with Z|Z
      · have ER : logend c=ρ := B ▸ Eq
        have J : lhVal ρ≤r := by simpa only [Z,arbResid_zero,ER] using Base
        have M0 : modeExp δ=1 := by rw [Z,modeExp,if_pos omega0_pos,zero_add]
        rw [limitCellEnd,limitCellNext,arbCrest,arbGrid,arbGridExp,M0]
        exact (add_le_add_iff_left _).2 J
      · have M2 : (2:O)≤modeExp δ := by
          unfold modeExp
          split
          · exact (show (2:O)=1+1 by norm_num).trans_le
              (add_le_add_left (one_le_iff_pos.2 Z) 1)
          · exact (show (2:O)<ω from by exact_mod_cast natCast_lt_omega0 2).le.trans (le_of_not_gt ‹¬δ<ω›)
        have S : limitCellEnd R a ξ c ρ<arbCrest c R a δ := by
          rw [limitCellEnd,limitCellNext,arbCrest,arbGrid,arbGridExp]
          rw [add_assoc v]
          apply (add_lt_add_iff_left v).2
          have L : a*(movingExp a c+1)+lhVal ρ < a*(movingExp a c+1)+a :=
            (add_lt_add_iff_left _).2 RL
          rw [←mul_add_one] at L
          exact L.trans_le (mul_le_mul_right
            (by rw [add_assoc,show (1:O)+1=2 by norm_num]; exact (add_le_add_iff_left _).2 M2) _)
        exact S.le.trans le_self_add
  have BE : e∈blockJBar R a ξ := by
    simpa only [e,limitCellEnd,limitCellNext,d,ξ,add_assoc] using
      ArbRoom_in_bar hR AA E K CP CA DA Q Room ((add_le_add_iff_left v).1
      (show v+(a*(d+1)+lhVal ρ)≤v+arbOffset c a δ r from by
        simpa only [e,limitCellEnd,limitCellNext,arbCrest,arbOffset,←add_assoc] using Eb))
  have BK : t+k∈blockJBar R a ξ := bar_bounds BE (le_self_add.trans le_self_add) TK
  have Rk : R 1 (t+k) e := by
    rcases eq_zero_or_pos ρ with Z|P
    · change R 1 (t+kappaVal R ρ) (t+lhVal ρ)
      rw [Z,kappaVal_zero hR,lhVal_zero,add_zero]
      exact (rows_refl hR) (by decide : 0 < (1:ℕ)) (by decide : (1:ℕ)≤2) t
    · obtain ⟨j,J⟩ := DT
      change R 1 (t+kappaVal R ρ) (t+lhVal ρ)
      rw [J]
      simpa only [K] using (smallInterval_recurrence hR a1 AA ai j _ _
        (P.trans_le (le_kappaVal hR (RA.trans AA))) (kappaVal_le_lhVal hR (RA.trans AA))
        (RL.le.trans_eq K.symm)).1.2 (kappaVal_spec hR (RA.trans AA)).2.1.1
  have RT (j : O) (J : v+a*j≤e) : R 2 v (v+a*j) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds BE le_self_add J,by rw [K]; exact dvd_add DV (dvd_mul_right _ _)⟩
  have Rp : R 1 p (t+k) := by
    have B' : v+kappaVal R a*(d+1)+kappaVal R ρ∈blockJBar R a ξ := by rw [K]; exact BK
    have G := (native_grid_to_residual hR AA E Q (i:=d) (j:=d+1)
      (show 0<d from mul_pos a1.pos (omega0_pos.trans_le le_self_add)) RK B').1.2
    rw [kIndex_kappaVal hR (RA.trans AA),mul_add_one] at G
    change R 1 (v+a*d) (v+a*(d+1)+k)
    simpa only [K,mul_add_one] using G Raw.1
  exact ⟨PT,TE,RT _ (PT.le.trans TE),RT _ TE,(laws hR).trans Rp Rk,BE,Eb⟩


#print axioms wide_outer_cell
end
end LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
