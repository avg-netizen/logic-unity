import LogicUnity.CrossRepo.DotWilkenMovingCoefficientRead
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalDetector
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenMovingCoefficientDetector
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
def MarkedMovingCarry (R : Rows) (Y : Finset O) (x q : O) : Prop :=
  ∃ s p t,CarryChain R x 0 s ∧ s<p ∧ p<t ∧ t<q ∧
    R 2 x p ∧ R 2 x t ∧ R 1 p q ∧ R 1 x q ∧
    ∃ f : O→O,SeedMap R Y f ∧ ∀ y∈Y,t<f y ∧ f y≤q

theorem marked_coefficient_raw_stop {a i j η : O} (E : IsEps a) (L : diagonalExp a ≤ i)
    (H : i<movingExp a ((ω:O)^η)) (Ca : (ω:O)^η<a) (IJ : i < j) :
    ∃ l<η, l<a ∧ ∀ z,rel1 a (a*i) z→z≤a*j+l := by
  obtain ⟨β,BP,BH,r,RA,X⟩ := moving_split E L H
  have βA := BH.trans Ca
  have Log := Wilken2021.logend_le_self β
  have Lη : logend β<η := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1
    ((opow_logend BP.ne').trans_lt ((tEnd_le BP.ne').trans_lt BH))
  have A : a*i+a≤a*j := (mul_add_one _ _).symm.trans_le (mul_le_mul_right (add_one_le_of_lt IJ) _)
  rcases eq_zero_or_pos r with rfl|RP
  · rw [add_zero] at X
    refine ⟨logend β,Lη,Log.trans_lt βA,fun z Z=>?_⟩
    have Z' : rel1 a (movingGrid a β) z := by
      change rel1 a (a*movingExp a β) z
      rwa [←X]
    have A' : movingGrid a β+a≤a*j := by
      change a*movingExp a β+a≤a*j
      rwa [←X]
    exact ((raw_moving_grid E BP βA).2.2.2 Z').trans (add_le_add_left A' _)
  · refine ⟨logend β,Lη,Log.trans_lt βA,fun z Z=>?_⟩
    have K := (moving_tail_reach E βA RP RA).2 (X ▸ Z)
    exact ((K.trans_eq (congrArg (fun x=>a*x+logend r) X.symm)).trans
      (((add_le_add_iff_left _).2 ((Wilken2021.logend_le_self r).trans_lt RA).le).trans A)).trans
      le_self_add

theorem marked_moving_read_grid {R : Rows} (hR : presents (·≤2) false R)
    {a ξ q η : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (EA : η<a)
    (Cut : phaseIndex a 0≤muVal R a) (Q : ξ≤muVal R a) (W : q≤lhVal a)
    {Y : Finset O} (Rank : SeedRank R Y (lhVal η))
    (Pat : MarkedMovingCarry R Y (nuVal R a ξ) q) :
    a^(ω+(ω:O)^η)≤muVal R a := by
  by_contra! Small
  rw [←moving_threshold E] at Small
  have CA : (ω:O)^η<a :=
    ((isNormal_opow one_lt_omega0).strictMono EA).trans_eq E
  have C1 : 1≤(ω:O)^η := one_le_iff_pos.2 (opow_pos _ omega0_pos)
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨s,p,t,J,SP,PT,TQ,RP,RT,RQ,_,f,Seed,Bounds⟩ := Pat
  let v := nuVal R a ξ
  have VD := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have KP := (native_kappa_gt_one hR AA E).pos
  have PB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RP
  have TB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RT
  obtain ⟨i,I⟩ := on_grid KP VD PB.2 (in_bar_lower PB.1)
  obtain ⟨j,Jt⟩ := on_grid KP VD TB.2 (in_bar_lower TB.1)
  obtain ⟨k,KS,U⟩ := chain_grid hR AA E Q J
  have KI : k < i := (mul_lt_mul_iff_right₀ KP).1 ((add_lt_add_iff_left _).1
    (KS.symm.trans_lt (SP.trans_eq I)))
  have IJ : i < j := (mul_lt_mul_iff_right₀ KP).1 ((add_lt_add_iff_left _).1
    (I.symm.trans_lt (PT.trans_eq Jt)))
  have I0 : diagonalExp a ≤ i := (edge_one a).symm.trans_le (U.trans KI).le
  have I1 := moving_grid_before_threshold hR AH E C1 CA Cut Small Q PB.1 I
  obtain ⟨l,Lη,LA,Stop⟩ := marked_coefficient_raw_stop E I0 I1 CA IJ
  have L1 := (NativeMuFirstLevel.eps_limit E a1.pos).add_one_lt LA
  let r := kappaVal R (l+1)
  have RL : r<kappaVal R a := kappaVal_strictMono hR L1 AA
  have rK : kIndex r=l+1 := kIndex_kappaVal hR (L1.trans AA)
  have Rl : r=lhVal l+1 := kappaVal_succ hR (L1.trans AA)
  have qR : q<t+r := lt_of_not_ge fun F=>by
    have TB' : t+r∈blockJBar R a ξ := by
      unfold blockJBar
      rcases Q.lt_or_eq with N|N
      · rw [if_pos N]
        have P2 := ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 AA ai Q).1 RT).1.2
        have V := nuVal_succ_eq_lh2_add_kappa hR a1 AA ai N
        exact ⟨(in_bar_lower TB.1).trans le_self_add,
          (((add_lt_add_iff_left _).2 RL).trans_le (add_le_add_left P2 _)).trans_eq V.symm⟩
      · rw [if_neg N.not_lt]
        exact ⟨(in_bar_lower TB.1).trans le_self_add,F.trans W⟩
    have R' := (laws hR).between RQ (PT.le.trans le_self_add) F
    rw [Jt] at TB' R'
    have Raw := (native_grid_to_residual hR AA E Q (i:=i) (j:=j) KI.bot_lt RL TB').1.1
    rw [←I,rK] at Raw
    exact (lt_add_one (a*j+l)).not_ge (by rw [add_assoc]; exact Stop _ (Raw R'))
  rw [Rl,←add_assoc] at qR
  have Q0 := Order.lt_add_one_iff.1 qR
  have Q1 : q-t≤lhVal l := (add_le_add_iff_left _).1
    ((Ordinal.add_sub_cancel_of_le TQ.le).trans_le Q0)
  have hl : lhVal l<a := (lhVal_lt_kappaVal_of_lt hR LA AA).trans_eq K
  have R0 := seeded_rank_read_inside_any_grid_cell hR AA E K TB.2 TQ.le (Q1.trans_lt hl)
    Seed Bounds Rank
  exact (lhVal_strictMono Lη (EA.trans AA)).not_ge (R0.trans Q1)

#print axioms marked_coefficient_raw_stop
#print axioms marked_moving_read_grid
end
end LogicUnity.CrossRepo.DotWilkenMovingCoefficientDetector
