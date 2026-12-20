import LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakLayer

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakRealize
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnDepthTwo (Ex)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeVariableRoofSyntax DotWilkenBridgeVariableRoofGeometry
open DotWilkenBridgeStackedRoofSyntax DotWilkenBridgeLimitRoofHead
open DotWilkenBridgeFiniteStrictFrame DotWilkenBridgeWideRestartSeed
open DotWilkenBridgeStrictRoomFrame DotWilkenBridgeUniformRestartFan
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeSecondStrictNativeWall DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeLimitWeakLayer DotWilkenBridgeDemandRoofGeometry
open DotWilkenBridgePositiveCanonicalDemand
open DotWilkenBridgeRootedRoofSeed
open RnCarlsonIncompressible RnCarlsonRecurrence
open AnswerCoreFirstChainThreshold
noncomputable section

theorem actual_bare_layer {R : Rows} (hR : presents (·≤2) false R)
    {a : O} {n : ℕ} (S : PhaseCycle R n a) :
    Layer n none R (nuVal R a (phaseIndex a n)) (phaseCrest R a n) := by
  obtain ⟨AH,E,Q⟩ := S
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have F := actual_phase_fan hR AA E Q
  rw [K] at F
  obtain ⟨y,z,s,F⟩ := F
  exact layer_of_fan hR F (by trivial)

theorem actual_planted_layer {R : Rows} (hR : presents (·≤2) false R)
    {a b : O} {n : ℕ} {P : RoofPredicate}
    (XP : ∀ R,Ex R (P R)) (PP : ∀ R x e,P R x e→x<e) (TP : Transports P)
    (A : PhaseCycle R n a) (BA : b<a) (Seed : Head P R 0 b) :
    Layer n (some P) R (nuVal R a (phaseIndex a n)) (phaseCrest R a n) := by
  obtain ⟨AH,E,Q⟩ := A
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let q := phaseIndex a n
  let v := nuVal R a q
  have F := actual_phase_fan hR aA E Q
  rw [K] at F
  obtain ⟨y,z,s,F⟩ := F
  obtain ⟨w,_,⟨vy,yz,zs,sw,Ry,Rz,Rw,RS⟩⟩ := F.core
  have V := nuVal_mem_nuSet hR a1 aA ai Q
  obtain ⟨j,J⟩ := V.2.1
  obtain ⟨l,L⟩ := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai Q).1 Ry).2
  have JL := (mul_lt_mul_iff_right₀ (native_kappa_gt_one hR aA E).pos).1 (J.symm.trans_lt (vy.trans_eq L))
  have AW : v+a≤y := by
    have T := ((isNormal_mul_right (native_kappa_gt_one hR aA E).pos).monotone
      (add_one_le_of_lt JL)).trans_eq L.symm
    rw [mul_add_one,←J,K] at T
    exact T
  have R0 (p q : O) (P : 0<p) (PQ : p≤q) (Q : q≤b) :
      (R 1 (v+p) (v+q) ↔ R 1 p q) ∧ (R 2 (v+p) (v+q) ↔ R 2 p q) := by
    have J' : v=kappaVal R a*j := J
    rw [J']
    exact smallInterval_recurrence hR a1 aA ai j p q P PQ ((Q.trans BA.le).trans_eq K.symm)
  have SP : Head P R v (v+b) := by
    change (rootedLeaf P a a1.pos XP PP).head R v (v+b)
    simpa only [add_zero] using rooted_leaf_positive_transport a1.pos XP PP TP R (v+·) 0 b
      (fun _ _ L=>(add_lt_add_iff_left _).2 L) R0 Seed
  have Pay : Payload (some P) R v y :=
    ⟨v+b,SP,((add_lt_add_iff_left _).2 BA).trans_le AW⟩
  exact layer_of_fan hR F Pay

theorem actual_layer_with_positive_demand {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} {n : ℕ} {c : Nat} {P : Option RoofPredicate}
    (PC : pattern 2 c) (Demand : ∀ t,PositiveCover c R 0 t ↔ r≤t)
    (A : PhaseCycle R n a) (Room : PhaseRoom R a n r)
    (F : Layer n P R (nuVal R a (phaseIndex a n)) (phaseCrest R a n)) :
    Head (LayerDemand n P (PositiveCover c)) R 0 (phaseCrest R a n+r) := by
  obtain ⟨AH,E,Q⟩ := A
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let q := phaseIndex a n
  let v := nuVal R a q
  let d := phaseCrest R a n
  have V := nuVal_mem_nuSet hR a1 aA ai Q
  have Dd : kappaVal R a∣d := by
    change kappaVal R a∣v+a*(phaseExp a n+1)
    exact dvd_add V.2.1 (K.symm ▸ dvd_mul_right _ _)
  have rL : d+r<d+kappaVal R a := (add_lt_add_iff_left _).2 (Room.1.trans_eq K.symm)
  have P0 := (positive_cover_residual_cell hR aA E Dd (le_self_add : d≤d+r) rL PC).2
    ((Demand _).2 (by rw [Ordinal.add_sub_cancel]))
  have B := phase_room_in_bar hR aA E K Q Room (le_rfl : phaseOffset a n r≤phaseOffset a n r)
  have Rx : R 1 v (d+r) := by
    simpa only [phaseOffset,phaseCrest,v,q,d,add_assoc] using (bar_rowone hR a1 aA ai Q B)
  exact ⟨v,a1.pos.trans_le (K.symm.trans_le V.1.1),⟨d,F,P0⟩,Rx⟩

#print axioms actual_bare_layer
#print axioms actual_planted_layer
#print axioms actual_layer_with_positive_demand
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakRealize
