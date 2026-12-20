import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenLimitDiagonalDetector
open DotWilkenLimitDiagonal DotWilkenLimitDiagonalRaw
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy
open DotWilkenThirdDiagonalGrid (band_raw_tail)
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
open RnKappaIndex (laws)
/-- A second carry reaches beyond the next row-two grid point. The initial
carry excludes the earlier positive residual at the zeroth grid. -/
def LimitCarry (R : Rows) (x q : O) : Prop :=
  ∃ s p t,CarryChain R x 0 s ∧ s<p ∧ p<t ∧ t<q ∧
    R 2 x p ∧ R 2 x t ∧ R 1 p q ∧ R 1 x q

theorem unit_kappa {R : Rows} (hR : presents (·≤2) false R) {a : O} (AA : a<A) (E : IsEps a) :
    kappaVal R 1=1 := by
  simpa only [zero_add,lhVal_zero] using kappaVal_succ hR (ξ:=0) (by simpa only [zero_add] using (one_lt_of_eps E).trans AA)

theorem pre_limit_tail_stops {a i : O} (E : IsEps a)
    (I : edge a 1 ≤ i) (J : i<limitEdge a) :
    ∀ j, i < j → ¬rel1 a (a*i) (a*j+1) := by
  intro j IJ H
  obtain ⟨n,N⟩ := edges_cofinal_limit E J
  have D := (edge_one a).symm.trans_le I
  obtain ⟨k,δ,B,X⟩ := after_diagonal D N
  have L : a*i+a < a*j+1 :=
    ((mul_add_one _ _).symm.trans_le (mul_le_mul_right (add_one_le_of_lt IJ) a)).trans_lt (lt_add_one _)
  rcases eq_zero_or_pos δ with rfl|P
  · rw [add_zero] at X
    apply L.not_ge
    rw [X] at H ⊢
    rw [←mul_add_one]
    exact (edge_carry E k).2.2.2 H
  · have G := band_raw_tail E P B k
    rw [←X] at G
    have U := (Wilken2021.logend_le_self δ).trans_lt B
    exact L.not_ge ((G.2 H).trans ((add_le_add_iff_left _).2 U.le))

theorem limit_carry_read_grid {R : Rows} (hR : presents (·≤2) false R)
    {a ξ q : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (Cut : phaseIndex a 0≤muVal R a) (Q : ξ≤muVal R a) (W : q≤lhVal a)
    (P : LimitCarry R (nuVal R a ξ) q) :
    a^(ω+ω)≤muVal R a := by
  by_contra! Small
  rw [←limit_edge_pow E] at Small
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨s,p,t,C,SP,PT,TQ,RP,RT,RQ,_⟩ := P
  let v := nuVal R a ξ
  have VD := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have KP := (native_kappa_gt_one hR AA E).pos
  have PB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RP
  have TB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RT
  obtain ⟨i,I⟩ := on_grid KP VD PB.2 (in_bar_lower PB.1)
  obtain ⟨j,J⟩ := on_grid KP VD TB.2 (in_bar_lower TB.1)
  obtain ⟨k,KS,U⟩ := chain_grid hR AA E Q C
  have KI : k < i := (mul_lt_mul_iff_right₀ KP).1 ((add_lt_add_iff_left _).1
    (KS.symm.trans_lt (SP.trans_eq I)))
  have IJ : i < j := (mul_lt_mul_iff_right₀ KP).1 ((add_lt_add_iff_left _).1
    (I.symm.trans_lt (PT.trans_eq J)))
  have I0 : edge a 1 ≤ i := U.le.trans KI.le
  have I1 : i<limitEdge a := by
    obtain ⟨u,_,VU⟩ := muVal_exists_opow hR AA E
    let F := (isNormal_opow one_lt_omega0).strictMono
    have UL := F.lt_iff_lt.1 (VU.symm.trans_lt Small)
    obtain ⟨n,N⟩ := edges_cofinal_limit E UL
    have Stop := before_edge hR AA E Cut (VU.trans_lt (F N)) Q PB.1 I
    have EL : edge a (n+1)<limitEdge a := by
      rw [edge,cutExp,←mul_add,limitEdge]
      exact (isNormal_mul_right a1.pos).strictMono ((add_lt_add_iff_left _).2 (natCast_lt_omega0 _))
    exact Stop.trans EL
  have U1 := unit_kappa hR AA E
  have T1B : t+kappaVal R 1∈blockJBar R a ξ := by
    rw [U1]
    unfold blockJBar
    rcases Q.lt_or_eq with M|M
    · rw [if_pos M]
      have P2 := ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 AA ai Q).1 RT).1.2
      have V := nuVal_succ_eq_lh2_add_kappa hR a1 AA ai M
      exact ⟨(in_bar_lower TB.1).trans le_self_add,
        (((add_lt_add_iff_left _).2 (native_kappa_gt_one hR AA E)).trans_le
          (add_le_add_left P2 _)).trans_eq V.symm⟩
    · rw [if_neg M.not_lt]
      exact ⟨(in_bar_lower TB.1).trans le_self_add,(add_one_le_of_lt TQ).trans W⟩
  have F : R 1 p (t+kappaVal R 1) := (laws hR).between RQ
    (PT.le.trans le_self_add) (by simpa only [U1] using add_one_le_of_lt TQ)
  rw [J] at T1B F
  have Y := (native_grid_to_residual hR AA E Q (i := i) (j := j)
    KI.bot_lt (kappaVal_strictMono hR (one_lt_of_eps E) AA) T1B).1.1
  rw [←I,kIndex_kappaVal hR ((one_lt_of_eps E).trans AA)] at Y
  exact pre_limit_tail_stops E I0 I1 _ IJ (Y F)

#print axioms pre_limit_tail_stops
#print axioms limit_carry_read_grid
end
end LogicUnity.CrossRepo.DotWilkenLimitDiagonalDetector
