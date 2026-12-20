import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOrder
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictFrame

namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomFrame
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnDepthTwo (Ex)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeStackedRoofSyntax
open DotWilkenBridgeStackedRoofGeometry (Cell)
open DotWilkenBridgeVariableRoofSyntax DotWilkenBridgeVariableRoofGeometry
open DotWilkenBridgeLimitRoofHead
open DotWilkenBridgeDemandRoofGeometry DotWilkenBridgePositiveCanonicalDemand
open DotWilkenBridgeFiniteStrictFrame DotWilkenBridgeWideTailGeometry DotWilkenBridgeWideRestartSeed
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOrder
open DotWilkenBridgeSecondStrictNativeWall DotWilkenBridgeLimitStrictGrid
open DotWilkenBridgePacketDescent (LocalIso no_proper_three_chain_below_native_first_host)
open DotWilkenBridgeNativeCellFold (in_bar_lower bar_bounds)
open DotWilkenBridgeSignedPacketRoof (signed_payload_compresses_below_epsilon_base)
open RnSerialCalibration (rows2_rows1)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2400000

def StrictDemandFrame (P Q : RoofPredicate) (R : Rows) (x e : O) : Prop :=
  (∃ d, StrictFrame P R x d ∧ Q R d e) ∧ R 1 x e

theorem strict_demand_ex {R : Rows} {P Q : RoofPredicate}
    (P0 : Ex R (Head P R)) (Q0 : Ex R (Q R)) (B : ∀ d e,Q R d e → d≤e) :
    Ex R (StrictDemandFrame P Q R) :=
  ((strict_frame_ex P0).comp Q0 B).guard (by decide)

theorem strict_demand_transports {P Q : RoofPredicate} (TP : Transports P) (TQ : Transports Q)
    (P0 : ∀ R x e,P R x e → x≤e) (Q0 : ∀ R x e,Q R x e → x≤e) :
    Transports (StrictDemandFrame P Q) := by
  rintro R x e f ⟨⟨d,P,D⟩,R1⟩ F Row
  have de := Q0 _ _ _ D
  have xd := weak_bare_lt (strict_frame_bare P)
  refine ⟨⟨f d,?_⟩,(Row x e le_rfl (xd.trans_le de).le le_rfl).1 R1⟩
  exact ⟨strict_frame_transports TP P0 P
    (fun u v X V U=>F u v X V (U.trans de))
    (fun u v X V U=>Row u v X V (U.trans de)),
    TQ D (fun u v X V U=>F u v (xd.le.trans X) V U)
      (fun u v X V U=>Row u v (xd.le.trans X) V U)⟩

theorem strict_demand_bare {R : Rows} {P Q : RoofPredicate} {x e : O}
    (Q0 : ∀ d e,Q R d e→d≤e) (H : StrictDemandFrame P Q R x e) : WeakBare R x e := by
  obtain ⟨⟨d,P,V⟩,Re⟩ := H
  obtain ⟨y,z,s,T,se,_⟩ := strict_frame_bare P
  exact ⟨y,z,s,T,se.trans (Q0 _ _ V),Re⟩

theorem positive_cover_bounds {R : Rows} {c : Nat} (PC : pattern 2 c) {x e : O}
    (H : PositiveCover c R x e) : x≤e := by
  obtain ⟨f,F,G⟩ := H
  have C : 0<size c := PC.1
  let i : Fin (size c) := ⟨0,C⟩
  exact (F i).1.le.trans (F i).2

theorem restart_room_supplies_strict_demand_frame {R : Rows} (hR : presents (·≤2) false R)
    {a b r : O} {c : Nat} {P : RoofPredicate}
    (PC : pattern 2 c) (Demand : ∀ t,PositiveCover c R 0 t ↔ r≤t)
    (XP : ∀ R,Ex R (P R)) (PP : ∀ R x e,P R x e → x<e) (TP : Transports P)
    (A : StrictCycle R a) (Room : RestartRoom R a r) (BA : b<a) (Seed : Head P R 0 b) :
    Head (StrictDemandFrame P (PositiveCover c)) R 0 (restartCrest R a+r) := by
  obtain ⟨AH,E,S⟩ := A
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let q := restartIndex a
  let v := nuVal R a q
  let d := restartCrest R a
  obtain ⟨Q,Pat,_⟩ := native_actual_grid_pentagon hR aA E
    ((DotWilkenBridgeNativeCycleLimitRoom.idx_power E).trans_lt S)
  rw [K] at Pat
  have H : RestartPentagon R v d := Pat
  obtain ⟨y,z,s,⟨vy,yz,zs,sd,Ry,Rz,Rd,RS⟩,Re⟩ := H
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
  have Dd : kappaVal R a∣d := by
    change kappaVal R a∣v+a*(a*ω+2)
    exact dvd_add V.2.1 (K.symm ▸ dvd_mul_right _ _)
  have rL : d+r<d+kappaVal R a := (add_lt_add_iff_left _).2 (Room.1.trans_eq K.symm)
  have P0 := (positive_cover_residual_cell hR aA E Dd (le_self_add : d≤d+r) rL PC).2
    ((Demand _).2 (by rw [Ordinal.add_sub_cancel]))
  have B := restart_room_in_bar hR aA E K Q Room (le_rfl : restartOffset a r≤restartOffset a r)
  have Rx : R 1 v (d+r) := by
    simpa only [restartIndex,restartOffset,restartCrest,v,q,d,add_assoc] using (bar_rowone hR a1 aA ai Q B)
  have SF : StrictFrame P R v d := by
    refine ⟨⟨y,z,s,⟨⟨vy,yz,zs,Ry,Rz,RS⟩,sd,Re⟩,
      ⟨v+b,SP,((add_lt_add_iff_left _).2 BA).trans_le AW⟩,?_⟩,Rd⟩
    simpa only [Gap,Nat.zero_add,Nat.cast_one] using add_one_le_of_lt sd
  exact ⟨v,a1.pos.trans_le (K.symm.trans_le V.1.1),⟨d,SF,P0⟩,Rx⟩

#print axioms strict_demand_ex
#print axioms restart_room_supplies_strict_demand_frame
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomFrame
