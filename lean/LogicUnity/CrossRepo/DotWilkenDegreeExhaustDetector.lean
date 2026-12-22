import LogicUnity.CrossRepo.DotWilkenDegreeExhaustNativeBound

namespace LogicUnity.CrossRepo.DotWilkenDegreeExhaustDetector
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1 on_grid native_kappa_gt_one admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open AnswerCoreFirstChainThreshold
open DotWilkenFiniteDegreeGrid DotWilkenPolynomialFan DotWilkenPolynomialSpan
open DotWilkenDegreeExhaustCaps DotWilkenDegreeExhaustNativeBound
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
set_option maxHeartbeats 9500000

def DegreeHost (N : ℕ) (R : Rows) (a : O) : Prop :=
  a ≤ nativeChainIndex 1 ∧ IsEps a ∧ (ω:O)^degreeFactor a (N+1) ≤ muVal R a

theorem initial_two_steps {R : Rows} {v p q : O} {n : ℕ} (N : 2 ≤ n)
    (F : InnerFan R v p n q) : ∃ z ≤ q,InnerFan R v p 2 z := by
  obtain ⟨d,D⟩ := Nat.exists_eq_add_of_le N
  rw [D] at F
  clear D N n
  induction d generalizing q with
  | zero => exact ⟨q,le_rfl,F⟩
  | succ d IH =>
    obtain ⟨s,S,J,_⟩ := F
    obtain ⟨z,Z,Y⟩ := IH J
    exact ⟨z,Z.trans S.le,Y⟩

theorem degree_signed_grid_read {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ q : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (Cut : phaseIndex a 0 ≤ muVal R a) (Q : ξ ≤ muVal R a) {N : ℕ} (NB : 2 ≤ N)
    (P : AnchoredGridFan R (N+1) (nuVal R a ξ) q) : DegreeHost N R a := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  let v := nuVal R a ξ
  obtain ⟨s,p,XS,C,SP,F,RP,RX⟩ := P
  obtain ⟨t2,T2,B⟩ := initial_two_steps (NB.trans (Nat.le_succ N)) F
  obtain ⟨t1,T1,B,R2⟩ := B
  obtain ⟨p0,T0,B,R1⟩ := B
  obtain ⟨E0,R0⟩ := B
  subst p0
  have U : DoubleGrid R v t2 :=
    ⟨⟨s,p,t1,C,SP,T0,T1,R0,R1,(laws hR).between RP (T0.trans T1).le T2,rows2_rows1 hR R2⟩,R2⟩
  have H0 := ((high_iff_cube_host hR AH).1 (double_grid_read hR AH E Cut Q U)).2.2
  refine ⟨AH,E,le_of_not_gt fun Small=>?_⟩
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have PB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 R0
  obtain ⟨i,I⟩ := on_grid (native_kappa_gt_one hR AA E).pos
    (nuVal_mem_nuSet hR a1 AA ai Q).2.1 PB.2 (in_bar_lower PB.1)
  have I1 := degree_grid_before hR AH E NB H0 Small Q PB.1 I
  rw [K] at I
  obtain ⟨d,Ds,Dd⟩ := chain_grid hR AA E Q C
  rw [K] at Ds
  rw [edge_one] at Dd
  have X : diagonalExp a < i := Dd.trans ((mul_lt_mul_iff_right₀ a1.pos).1
    ((add_lt_add_iff_left _).1 (Ds.symm.trans_lt (SP.trans_eq I))))
  have Fan : InnerFan R v (v+a*i) (N+1) q := I ▸ F
  have Reach : R 1 (v+a*i) q := I ▸ RP
  obtain ⟨B,Rw⟩ := native_fan_span_index hR AH E Q Fan Reach
  have B' : v+kappaVal R a*(i+↑(N+1))+kappaVal R 0∈blockJBar R a ξ := by
    rw [K,kappaVal_zero hR,add_zero]; exact B
  have M := (native_grid_to_residual hR AA E Q (i:=i) (j:=i+↑(N+1)) X.bot_lt
    (kappaVal_strictMono hR a1.pos AA) B').1.1
  rw [kIndex_kappaVal hR (a1.pos.trans AA),kappaVal_zero hR,add_zero,add_zero,K] at M
  exact degree_no_excess_raw E (one_le_two.trans NB) X.le I1 (M Rw)

theorem degree_fan_forces_host {R : Rows} (hR : presents (· ≤ 2) false R)
    {x q : O} (QH : q < nativeChainIndex 1) (X : 0 < x) {N : ℕ} (NB : 2 ≤ N)
    (P : AnchoredGridFan R (N+1) x q) : ∃ a < q,DegreeHost N R a := by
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
  have P' : AnchoredGridFan R (N+1) v (q-k) := by
    rw [show v=x-k from W.start]
    exact Map (·-k) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  exact ⟨a,W.base_lt,degree_signed_grid_read hR AH E Cut W.admitted NB P'⟩

#print axioms degree_fan_forces_host
end
end LogicUnity.CrossRepo.DotWilkenDegreeExhaustDetector
