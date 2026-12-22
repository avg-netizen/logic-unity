import LogicUnity.CrossRepo.DotWilkenLeadVertexRead

namespace LogicUnity.CrossRepo.DotWilkenLeadVertexDetector
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeDiagonalCapRaw (diagonalExp)
open WilkenLocation (edge_one CarryChain chain_grid)
open DotWilkenBridgeRelativeWallAdd (relativeWallIndex)
open DotWilkenAckermannEndpointRaw DotWilkenQuaternaryCubeArithmetic
open DotWilkenCubeOuterLeadingCut DotWilkenLeadVertexRead
open DotWilkenLimitDiagonalDetector DotWilkenLimitDiagonal
open DotWilkenLimitInnerPrefix DotWilkenMovingCoefficientDetector
open DotWilkenMovingCoefficientRead
open DotWilkenBridgeNativeMarkedGate DotWilkenBridgeMixedCapGeometry
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeBarAssembly
open DotWilkenBridgeNativeRestartGrid
open DotWilkenBridgeLimitWeakNormalize (normalized_layer_fan)
open DotWilkenBridgeUniformRestartFan (GridFan)
open DotWilkenBridgeEpsilonHullMarkers
open DotWilkenBridgeGridCoordinates
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open DotWilkenHeight RnCarlsonRow2Recurrence
open RnCarlsonIncompressible (IsCovering covering_lt_of_rowOne)
open DotWilkenBridgeUniformRestartCore (phaseIndex)
open DotWilkenQuaternaryCubeLocation (high_iff_cube_host)
noncomputable section
set_option maxHeartbeats 8000000

def LeadCarry (R : Rows) (x q : O) : Prop :=
  ∃ p u t,DoubleGrid R x p ∧ p < u ∧ u < t ∧ t < q ∧
    R 2 x u ∧ R 2 x t ∧ R 2 x q ∧ R 1 u q

theorem lead_carry_support {R : Rows} {x q : O} (P : LeadCarry R x q) :
    ∃ D : Finset O,x∈D ∧ q∈D ∧ (∀ u∈D,x ≤ u ∧ u ≤ q) ∧
      ∀ f : O→O,IsCovering R D f→LeadCarry R (f x) (f q) := by
  obtain ⟨p,u,t,J,PU,UT,TQ,RU,RT,RQ,Reach⟩ := P
  obtain ⟨D,DX,DP,B,M⟩ := double_grid_support J
  let S := insert q (insert t (insert u D))
  have X (y) (Y : y∈D) : y∈S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem Y))
  have U : u∈S := by simp [S]
  have T : t∈S := by simp [S]
  have Q : q∈S := by simp [S]
  have XP := (B p DP).1
  refine ⟨S,X _ DX,Q,?_,?_⟩
  · intro y Y
    simp only [S,Finset.mem_insert] at Y
    rcases Y with rfl|rfl|rfl|Y
    · exact ⟨XP.trans (PU.trans (UT.trans TQ)).le,le_rfl⟩
    · exact ⟨XP.trans (PU.trans UT).le,TQ.le⟩
    · exact ⟨XP.trans PU.le,(UT.trans TQ).le⟩
    · exact ⟨(B _ Y).1,(B _ Y).2.trans (PU.trans (UT.trans TQ)).le⟩
  · intro f F
    exact ⟨f p,f u,f t,M f ⟨(fun x X0 y Y0 Z=>F.1 x (X _ X0) y (X _ Y0) Z),
      (fun x X0 y Y0 Z=>F.2.1 x (X _ X0) y (X _ Y0) Z),
      (fun x X0 y Y0 Z=>F.2.2 x (X _ X0) y (X _ Y0) Z)⟩,
      F.1 _ (X _ DP) _ U PU,F.1 _ U _ T UT,F.1 _ T _ Q TQ,
      F.2.2 _ (X _ DX) _ U RU,F.2.2 _ (X _ DX) _ T RT,F.2.2 _ (X _ DX) _ Q RQ,
      F.2.1 _ U _ Q Reach⟩

theorem reflect_lead_carry {R : Rows} (hR : presents (· ≤ 2) false R)
    {a q L : O} (H : R 1 a L) (T : q < L) (P : ∃ x,0 < x ∧ LeadCarry R x q) :
    ∃ t < a,∃ x,0 < x ∧ LeadCarry R x t := by
  obtain ⟨x,X,F⟩ := P
  obtain ⟨D,DX,DQ,B,M⟩ := lead_carry_support F
  let Y := insert (0:O) D
  have I {u : O} (U : u∈D) : u∈Y := Finset.mem_insert_of_mem U
  have M0 : (0:O)∈Y := Finset.mem_insert_self _ _
  have Below (u) (U : u∈Y) : u < L := by
    rcases Finset.mem_insert.1 U with rfl|U
    · exact zero_le.trans_lt T
    · exact (B _ U).2.trans_lt T
  obtain ⟨f,C,FA,FL⟩ := covering_lt_of_rowOne hR H Below
  have f0 := (FL 0 M0).antisymm zero_le
  have fx : 0 < f x := by simpa only [f0] using C.1 _ M0 _ (I DX) X
  exact ⟨f q,FA _ (I DQ),f x,fx,M f ⟨(fun p P q Q=>C.1 p (I P) q (I Q)),
    (fun p P q Q=>C.2.1 p (I P) q (I Q)),(fun p P q Q=>C.2.2 p (I P) q (I Q))⟩⟩

theorem lead_grid_read {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ q : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (Cut : phaseIndex a 0 ≤ muVal R a) (Q : ξ ≤ muVal R a)
    (J : LeadCarry R (nuVal R a ξ) q) : NextLeadHost R a := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  let v := nuVal R a ξ
  obtain ⟨p,u,t,F,PU,UT,TQ,RU,RT,RQ,Reach⟩ := J
  have H := (high_iff_cube_host hR AH).1 (double_grid_read hR AH E Cut Q F)
  refine ⟨AH,E,le_of_not_gt fun Small=>?_⟩
  obtain ⟨⟨s,b,c,C,SB,BC,CP,RB,RC,RP,_⟩,RP2⟩ := F
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨d,D,DI⟩ := chain_grid hR AA E Q C
  have D0 : v+a*diagonalExp a ≤ b := by
    rw [K] at D
    rw [edge_one] at DI
    exact ((add_le_add_iff_left _).2 (mul_le_mul_right DI.le a)).trans (D.symm.trans_lt SB).le
  have B := two_step_locates_first_cube hR AH E H.2.2 Small Q D0 BC CP RB RC RP2 RP
  have U := two_step_locates_first_cube hR AH E H.2.2 Small Q
    (D0.trans (BC.trans (CP.trans PU)).le) UT TQ RU RT RQ Reach
  exact ((BC.trans (CP.trans PU)).trans_eq U).ne B

theorem lead_carry_forces_next {R : Rows} (hR : presents (· ≤ 2) false R)
    {x q : O} (QH : q < nativeChainIndex 1) (X : 0 < x) (P : LeadCarry R x q) :
    ∃ a < q,a∈Set.range nextLead := by
  have P0 := P
  obtain ⟨p,u,t,F,PU,UT,TQ,RU,RT,RQ,Reach⟩ := P
  obtain ⟨⟨s,b,c,C,SB,BC,CP,_,_,_,Rx⟩,_⟩ := F
  obtain ⟨y,z,w,d,e,G,DE,ES,_,_⟩ := C
  obtain ⟨W⟩ := normalized_layer_fan hR QH X (show GridFan R x y z w 0 d from G)
    ((DE.trans ES).le.trans (SB.trans (BC.trans (CP.trans (PU.trans (UT.trans TQ))))).le)
    (RnSerialCalibration.rows2_rows1 hR RQ)
  let a := W.a
  let k := W.shift
  let ξ := W.ξ
  let v := nuVal R a ξ
  let L := W.local_iso
  obtain ⟨AH,E,Cut⟩ := W.phase
  obtain ⟨D,DX,DT,Bounds,Map⟩ := lead_carry_support P0
  have P' : LeadCarry R v (q-k) := by
    rw [show v=x-k from W.start]
    exact Map (·-k) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  have HT := lead_grid_read hR AH E Cut W.admitted P'
  exact ⟨a,W.base_lt,(nextLead_iff hR AH).1 HT⟩

#print axioms lead_grid_read
#print axioms lead_carry_forces_next
end
end LogicUnity.CrossRepo.DotWilkenLeadVertexDetector
