import LogicUnity.CrossRepo.DotWilkenLimitDiagonalReflect
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenLimitDiagonalExact
open DotWilkenLimitDiagonalDetector DotWilkenLimitDiagonalReflect
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeNativeCellFold (bar_bounds)
open DotWilkenLimitDiagonal DotWilkenLimitDiagonalRaw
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
open RnKappaIndex (laws)
def limitQ (a : O) : O := (ω:O)^limitEdge a
def limitPeak (R : Rows) (a : O) : O := nuVal R a (limitQ a)+a*(limitEdge a+1)+1

theorem limit_peak_witness {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (Q : limitQ a≤muVal R a) :
    (∃ x,0<x ∧ LimitCarry R x (limitPeak R a)) ∧ limitPeak R a≤lhVal a ∧
      (limitQ a<muVal R a→limitPeak R a<lhVal a) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have K1 := unit_kappa hR AA E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let e := limitEdge a
  let ξ := limitQ a
  let v := nuVal R a ξ
  let p := v+a*e
  let t := v+a*(e+1)
  let q := limitPeak R a
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have VP : 0<v := a1.pos.trans_le (K.symm.trans_le V.1.1)
  have Raw := raw_limit_edge E
  have L : IsSuccLimit e := limit_edge_isSuccLimit E
  have TQ : t<q := lt_add_one t
  have Nonterm (I : ξ<muVal R a) : q<nuVal R a (ξ+1) := by
    have No : ¬∃ j,relativeWallIndex a (a*e)=a*(j+1) := by
      rintro ⟨j,J⟩
      have Z : (a*(e+1)+1)%a=0 := by
        rw [mul_add_one,←show relativeWallIndex a (a*e)=a*e+a+1 from Raw.2.1,
          J,mul_mod]
      rw [mul_add_mod_self,Ordinal.mod_eq_of_lt a1] at Z
      exact one_ne_zero Z
    have C := (nonterminal_limit_cap_exact hR AA E L I).2 No
    rw [Raw.2.1] at C
    have W : nuWidth R a ξ=a*e+a+1+a := by
      change nuWidth R a ((ω:O)^e)=_
      rw [←powerWidthIdx_mul hR AA E I,K]
      exact C
    have N := nuWidth_endpoint hR AA E I
    rw [W,←add_assoc,←add_assoc,←mul_add_one] at N
    exact (lt_add_of_pos_right q a1.pos).trans_eq N
  have B : q∈blockJBar R a ξ := by
    unfold blockJBar
    rcases Q.lt_or_eq with I|I
    · rw [if_pos I]; exact ⟨le_self_add.trans le_self_add,Nonterm I⟩
    · rw [if_neg I.not_lt]
      obtain ⟨w,W,Lo,_⟩ := terminal_limit_root_wall hR AA E L I
      rw [W,Raw.2.1,←mul_add_one] at Lo
      have G := (chart_adjunction hR AA E V.1.2).2 Lo
      rw [lift_mul_add a1,K,K1] at G
      exact ⟨le_self_add.trans le_self_add,G⟩
  let s := v+a*(edge a 1+1)
  have LE : edge a 1+1<e := by
    calc
      _ < edge a 1+a := (add_lt_add_iff_left _).2 a1
      _ = edge a 2 := (edge_succ a 1).symm
      _ < e := by
        change edge a 2<limitEdge a
        rw [edge,cutExp,←mul_add,limitEdge]
        exact (isNormal_mul_right a1.pos).strictMono
          ((add_lt_add_iff_left _).2 (natCast_lt_omega0 2))
  have SP : s<p := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono LE)
  have PT : p<t := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono (lt_add_one e))
  have C : CarryChain R v 0 s :=
    chain_in_bar hR AH E Q 0 (bar_bounds B le_self_add (SP.trans (PT.trans TQ)).le)
  have DV : a∣v := (congrArg (fun k=>k∣v) K).mp V.2.1
  have RT (j : O) (J : v+a*j≤q) : R 2 v (v+a*j) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds B le_self_add J,by rw [K]; exact dvd_add DV (dvd_mul_right _ _)⟩
  have RQ : R 1 p q := by
    have B' : v+kappaVal R a*(e+1)+kappaVal R 1∈blockJBar R a ξ := by rw [K,K1]; exact B
    have H := (native_grid_to_residual hR AA E Q (i:=e) (j:=e+1) (show 0<e from mul_pos a1.pos (omega0_pos.trans_le le_self_add))
      (kappaVal_strictMono hR a1 AA) B').1.2
    rw [kIndex_kappaVal hR (a1.trans AA),mul_add_one] at H
    have J := H Raw.2.2.1
    change R 1 (v+a*e) (v+a*(e+1)+1)
    simpa only [K,K1,mul_add_one] using J
  exact ⟨⟨v,VP,s,p,t,C,SP,PT,TQ,RT _ (PT.trans TQ).le,RT _ TQ.le,
    RQ,bar_rowone hR a1 AA ai Q B⟩,
    ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2,
    fun I=>(Nonterm I).trans_le (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt I)).1.2⟩

theorem limit_native_exact {R : Rows} (hR : presents (·≤2) false R) :
    muVal R limitVertex=limitVertex^(ω+ω) ∧ lhVal limitVertex=limitPeak R limitVertex := by
  let a := limitVertex
  have AH := limitVertex_lt
  have E := limitVertex_eps
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have Q : limitQ a≤muVal R a := (limit_edge_pow E).trans_le (limitVertex_lower hR)
  obtain ⟨P,W,Strict⟩ := limit_peak_witness hR AH.le E Q
  have Reach : R 1 a (lhVal a) := by
    have H := (kappaVal_spec hR AA).2.1.1
    change R 1 (kappaVal R a) (lhVal a) at H
    rwa [K] at H
  have No : ¬limitPeak R a < lhVal a := by
    intro L
    obtain ⟨t,TA,x,X,J⟩ := reflect_limit_carry hR Reach L P
    obtain ⟨b,BT,BH,BE,BM⟩ := limit_carry_forces_power hR (TA.trans AH) X J
    exact (BT.trans TA).not_ge ((limit_first hR).2 ⟨BH,BE,BM⟩)
  have MQ : muVal R a=limitQ a := (le_of_not_gt fun H=>No (Strict H)).antisymm Q
  exact ⟨MQ.trans (limit_edge_pow E),(le_of_not_gt No).antisymm W⟩

#print axioms limit_peak_witness
#print axioms limit_native_exact
end
end LogicUnity.CrossRepo.DotWilkenLimitDiagonalExact
