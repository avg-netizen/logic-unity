import LogicUnity.CrossRepo.WilkenLocationChain

/-!
# Reading a chain in a normalized bar and detecting the corresponding power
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
noncomputable section
set_option maxHeartbeats 5400000

theorem chain_grid {R : Rows} (hR : presents (·≤2) false R)
    {a ξ : O} (AA : a<A) (E : IsEps a) (Q : ξ≤muVal R a)
    {n : ℕ} {t : O} (P : CarryChain R (nuVal R a ξ) n t) :
    ∃ j,t=nuVal R a ξ+kappaVal R a*j ∧ edge a (n+1)<j := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  have VK := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have KP := (native_kappa_gt_one hR AA E).pos
  have Rows (p : O) (R2 : R 2 v p) : ∃ j,p=v+kappaVal R a*j := by
    have P := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 R2
    exact on_grid KP VK P.2 (in_bar_lower P.1)
  induction n generalizing t with
  | zero =>
    obtain ⟨j,T,J⟩ := post_fan_grid_lower_bound hR AA E Q (n:=0) P
    rw [postExp,Nat.cast_zero,add_zero] at J
    exact ⟨j,T,(edge_one a).trans_lt ((lt_add_one _).trans_le J)⟩
  | succ n IH =>
    obtain ⟨s,p,F,G,H,Rp,Rt,Rpt,_⟩ := P
    obtain ⟨k,K,L⟩ := IH F
    obtain ⟨i,IP⟩ := Rows p Rp
    obtain ⟨j,JT⟩ := Rows t Rt
    have IL : i<j := (mul_lt_mul_iff_right₀ KP).1
      ((add_lt_add_iff_left v).1 (IP.symm.trans_lt (H.trans_eq JT)))
    have KI : k < i := (mul_lt_mul_iff_right₀ KP).1
      ((add_lt_add_iff_left v).1 (K.symm.trans_lt (G.trans_eq IP)))
    have I := L.trans KI
    have T := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 Rt
    have TB : v+kappaVal R a*j+kappaVal R 0∈blockJBar R a ξ := by
      rw [kappaVal_zero hR,add_zero,←JT]; exact T.1
    have KP0 : kappaVal R 0<kappaVal R a := by rw [kappaVal_zero hR]; exact KP
    have RR := (native_grid_to_residual hR AA E Q I.bot_lt KP0 TB).1.1
    have Raw := RR (by rw [kappaVal_zero hR,add_zero,←JT,←IP]; exact Rpt)
    rw [kIndex_kappaVal hR AA.pos,add_zero] at Raw
    have J : edge a (n+1+1) ≤ i := le_of_not_gt fun U=>between_edges E I U IL Raw
    exact ⟨j,JT,J.trans_lt IL⟩

theorem chain_forces_power {R : Rows} (hR : presents (·≤2) false R)
    {x t : O} {n : ℕ} (TH : t<nativeChainIndex 1) (X : 0<x) (P : CarryChain R x n t) :
    ∃ b<t,b≤nativeChainIndex 1 ∧ IsEps b ∧ (ω:O)^edge b (n+1)≤muVal R b := by
  obtain ⟨e,ET,C⟩ := chain_start P
  obtain ⟨y,z,s,d,p,F,DP,PE,_,_,_,_⟩ := C
  obtain ⟨W⟩ := normalized_layer_fan hR TH X (show GridFan R x y z s 0 d from F)
    ((DP.trans PE).le.trans ET) (chain_rows P).2.2
  let a := W.a
  let k := W.shift
  let ξ := W.ξ
  let v := nuVal R a ξ
  let L := W.local_iso
  obtain ⟨AH,E,Cut⟩ := W.phase
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨D,DX,DT,Bounds,Map⟩ := chain_support P
  have P' : CarryChain R v n (t-k) := by
    rw [show v=x-k from W.start]
    exact Map (·-k) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  obtain ⟨j,J,JP⟩ := chain_grid hR AA E W.admitted P'
  have Z := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai W.admitted).1 (chain_rows P').2.1).1
  refine ⟨a,W.base_lt,AH,E,le_of_not_gt fun Small=>?_⟩
  exact (before_edge hR AA E Cut Small W.admitted Z J).not_ge JP.le

#print axioms chain_grid
#print axioms chain_forces_power
end
end LogicUnity.CrossRepo.WilkenLocation
