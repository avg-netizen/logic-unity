import LogicUnity.CrossRepo.WilkenLocationRealize

/-!
# The exact cap and wall at the first host of a finite diagonal, given the lower bound
-/

namespace LogicUnity.CrossRepo.WilkenLocation
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
open RnCarlson2016Part1Sec2
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open RnCarlsonIncompressible DotWilkenBridgeGridCoordinates
open DotWilkenBridgePostDiagonalTransfinite DotWilkenBridgeMixedCapGeometry
open DotAnswerCoreWall (native_kappa_gt_one on_grid)
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeUniformRestartFan DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeLimitWeakNormalize DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgePostDiagonalFan DotWilkenBridgePostDiagonalRealize
open DotWilkenBridgeMixedCapExact
open RnKappaIndex (laws)
open WilkenBridgePostDiagonalTransfiniteHosts (later_grid_carry_of_mem_bar)
noncomputable section
set_option maxHeartbeats 5400000

def peak (R : Rows) (a : O) (n : ℕ) : O :=
  nuVal R a ((ω:O)^(edge a (n+1)+1))+a*(edge a (n+1)+1)

theorem peak_witness {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (n : ℕ)
    (Q : (ω:O)^(edge a (n+1)+1)≤muVal R a) :
    let t := peak R a n
    (∃ x,0<x ∧ CarryChain R x n t) ∧ t≤lhVal a ∧
      ((ω:O)^(edge a (n+1)+1)<muVal R a→t<lhVal a) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let e := edge a (n+1)
  let q := (ω:O)^(e+1)
  let v := nuVal R a q
  let t := peak R a n
  have ap := a1.pos
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have vp : 0<v := ap.trans_le (K.symm.trans_le V.1.1)
  have Nonterm (N : q<muVal R a) : t<nuVal R a (q+1) := by
    have C := tail_cap hR AA E n 1 a1 N
    have W : nuWidth R a q=a*(e+1)+a := by
      rw [←powerWidthIdx_mul hR AA E N,K,←mul_add_one]
      exact C
    have T := nuWidth_endpoint hR AA E N
    rw [W,←add_assoc] at T
    exact (lt_add_of_pos_right t ap).trans_eq T
  have Bar : t∈blockJBar R a q := by
    unfold blockJBar
    rcases Q.lt_or_eq with N|N
    · rw [if_pos N]; exact ⟨le_self_add,Nonterm N⟩
    · rw [if_neg N.not_lt]
      have X : a*(e+1)≤lowerChart R a v (lhVal a) :=
        (terminal_interior hR AA E n zero_lt_one a1 N.symm).1
      have H := (chart_adjunction hR AA E V.1.2).2 X
      rw [←add_zero (a*(e+1)),lift_mul_add ap,K,kappaVal_zero hR,add_zero] at H
      exact ⟨le_self_add,H⟩
  exact ⟨⟨v,vp,chain_in_bar hR AH E Q n Bar⟩,
    ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨q,Q,Bar⟩).2,
    fun I=>(Nonterm I).trans_le (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt I)).1.2⟩

theorem first_peak {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (n : ℕ)
    (Q : (ω:O)^(edge a (n+1)+1)≤muVal R a)
    (Small : ∀ b<a,IsEps b→muVal R b<(ω:O)^edge b (n+1)) :
    muVal R a=(ω:O)^(edge a (n+1)+1) ∧ lhVal a=peak R a n := by
  obtain ⟨P,TL,Strict⟩ := peak_witness hR AH E n Q
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have Reach : R 1 a (lhVal a) := by
    have H := (kappaVal_spec hR AA).2.1.1
    change R 1 (kappaVal R a) (lhVal a) at H
    rw [K] at H
    exact H
  have No : ¬peak R a n<lhVal a := by
    intro T
    obtain ⟨t,TA,x,X,J⟩ := reflect_chain hR Reach T P
    obtain ⟨b,BT,_,BE,BM⟩ := chain_forces_power hR (TA.trans_le AH) X J
    exact (Small b (BT.trans TA) BE).not_ge BM
  exact ⟨(le_of_not_gt (fun H=>No (Strict H))).antisymm Q,(le_of_not_gt No).antisymm TL⟩

#print axioms peak_witness
#print axioms first_peak
end
end LogicUnity.CrossRepo.WilkenLocation
