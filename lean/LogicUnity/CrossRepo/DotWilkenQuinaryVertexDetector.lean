import LogicUnity.CrossRepo.DotWilkenPolynomialFan

namespace LogicUnity.CrossRepo.DotWilkenQuinaryVertexDetector
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1 on_grid native_kappa_gt_one admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open AnswerCoreFirstChainThreshold
open DotWilkenPolynomialFan DotWilkenPolynomialSpan
open DotWilkenQuinaryVertexRead DotWilkenQuartExactCut
open DotWilkenAckermannEndpointRaw (ackExp DoubleGrid double_grid_read)
open DotWilkenAckermannEndpointExact (ackQ)
open DotWilkenQuaternaryCubeLocation (high_iff_cube_host)
open DotWilkenBridgeDiagonalCapRaw (diagonalExp)
open DotWilkenBridgeLimitWeakNormalize (normalized_layer_fan)
open DotWilkenBridgeUniformRestartFan (GridFan)
open DotWilkenBridgeUniformRestartCore (phaseIndex)
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open DotWilkenBridgeGridCoordinates
open DotWilkenLimitInnerFan (InnerFan inner_fan_rows)
open WilkenLocation (CarryChain edge_one chain_grid)
open RnSerialCalibration (rows2_rows1)
open RnKappaIndex (laws)
noncomputable section
set_option maxHeartbeats 9000000

theorem quinary_grid_read {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ q : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (Cut : phaseIndex a 0 ≤ muVal R a) (Q : ξ ≤ muVal R a)
    (P : AnchoredGridFan R 3 (nuVal R a ξ) q) : NextArityHost R a := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  let v := nuVal R a ξ
  obtain ⟨s,p,XS,C,SP,F,RP,RX⟩ := P
  have HH := F
  obtain ⟨t2,T2,F,RQ⟩ := F
  obtain ⟨t1,T1,F,R2⟩ := F
  obtain ⟨p0,T0,F,R1⟩ := F
  obtain ⟨E0,R0⟩ := F
  subst p0
  have U : DoubleGrid R v t2 :=
    ⟨⟨s,p,t1,C,SP,T0,T1,R0,R1,(laws hR).between RP (T0.trans T1).le T2.le,rows2_rows1 hR R2⟩,R2⟩
  have H0 := ((high_iff_cube_host hR AH).1 (double_grid_read hR AH E Cut Q U)).2.2
  refine ⟨AH,E,le_of_not_gt fun Small=>?_⟩
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have PB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 R0
  obtain ⟨i,I⟩ := on_grid (native_kappa_gt_one hR AA E).pos
    (nuVal_mem_nuSet hR a1 AA ai Q).2.1 PB.2 (in_bar_lower PB.1)
  have I1 := native_grid_before_arity hR AH E H0 Small Q PB.1 I
  rw [K] at I
  obtain ⟨d,Ds,Dd⟩ := chain_grid hR AA E Q C
  rw [K] at Ds
  rw [edge_one] at Dd
  have X : diagonalExp a < i := Dd.trans ((mul_lt_mul_iff_right₀ a1.pos).1
    ((add_lt_add_iff_left _).1 (Ds.symm.trans_lt (SP.trans_eq I))))
  have Fan : InnerFan R v (v+a*i) 3 q := I ▸ HH
  have Reach : R 1 (v+a*i) q := I ▸ RP
  obtain ⟨B,Rw⟩ := native_fan_span_index hR AH E Q Fan Reach
  have B' : v+kappaVal R a*(i+↑(3:ℕ))+kappaVal R 0∈blockJBar R a ξ := by
    rw [K,kappaVal_zero hR,add_zero]; exact B
  have M := (native_grid_to_residual hR AA E Q (i:=i) (j:=i+↑(3:ℕ)) X.bot_lt
    (kappaVal_strictMono hR a1.pos AA) B').1.1
  rw [kIndex_kappaVal hR (a1.pos.trans AA),kappaVal_zero hR,add_zero,add_zero,K] at M
  exact raw_no_three_before_arity E X.le I1 (by simpa only [Nat.cast_ofNat] using M Rw)

theorem quinary_fan_forces_arity {R : Rows} (hR : presents (· ≤ 2) false R)
    {x q : O} (QH : q < nativeChainIndex 1) (X : 0 < x) (P : AnchoredGridFan R 3 x q) :
    ∃ a < q,a∈Set.range nextArity := by
  have P0 := P
  obtain ⟨s,p,XS,C,SP,F,RP,RX⟩ := P
  obtain ⟨y,z,w,d,e,G,DE,ES,_,_⟩ := C
  obtain ⟨W⟩ := normalized_layer_fan hR QH X (show GridFan R x y z w 0 d from G)
    ((DE.trans ES).le.trans (SP.le.trans (inner_fan_rows F).1)) RX
  let a := W.a
  let k := W.shift
  let ξ := W.ξ
  let v := nuVal R a ξ
  let L := W.local_iso
  obtain ⟨AH,E,Cut⟩ := W.phase
  obtain ⟨D,DX,DT,Bounds,Map⟩ := anchored_fan_support P0
  have P' : AnchoredGridFan R 3 v (q-k) := by
    rw [show v=x-k from W.start]
    exact Map (·-k) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  exact ⟨a,W.base_lt,(nextArity_iff hR AH).1 (quinary_grid_read hR AH E Cut W.admitted P')⟩

#print axioms quinary_fan_forces_arity
end
end LogicUnity.CrossRepo.DotWilkenQuinaryVertexDetector
