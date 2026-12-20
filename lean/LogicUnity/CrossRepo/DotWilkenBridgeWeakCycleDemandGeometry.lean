import LogicUnity.CrossRepo.DotWilkenBridgeWeakCycleOrder
import LogicUnity.CrossRepo.DotWilkenBridgeDemandRoofPackets

namespace LogicUnity.CrossRepo.DotWilkenBridgeWeakCycleDemandGeometry
open Ordinal Order OriginalProblems.Patterns Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open RnKappaIndex (laws)
open RnDepthTwo (Ex)
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeCycleLimitAssembly (nu_limit_power)
open DotWilkenBridgeNativeSecondTower (G)
open DotWilkenBridgeFirstOrdinaryLimitFull
open DotWilkenBridgeCycleOrderCofinality (ExactCycle)
open DotWilkenBridgeLeastPureTail (Tail4)
open DotWilkenBridgePromotedTail
open DotWilkenBridgeSeedFamilyExtension
open RnCarlsonIncompressible
open DotWilkenBridgePacketDescent (LocalIso)
open DotWilkenBridgeNativeCellFold (bar_bounds)
open AnswerCoreFirstChainThreshold
open Wilken2021 (IsEps one_lt_of_eps)
open DotWilkenBridgeStackedRoofSyntax DotWilkenBridgeLimitRoofHead
open DotWilkenBridgeLimitRoofNormalize DotWilkenBridgeLimitRoofCalibrate
open DotWilkenBridgePacketDescent (no_proper_three_chain_below_native_first_host)
open DotWilkenBridgeSignedPacketRoof (signed_payload_compresses_below_epsilon_base)
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open RnSerialCalibration (rows2_rows1)
open DotWilkenBridgeVariableRoofSyntax DotWilkenBridgeStackedRoofGeometry
open DotWilkenBridgeLeastPureTail (exact_power_tail_lower)
open DotWilkenBridgePureLimitTail (grid_root_pure_limit_tail_gate)
open DotWilkenBridgeVariableRoofGeometry (WeakBare weak_bare_lt weak_bare_row rootedLeaf rooted_leaf_positive_transport)
open DotWilkenBridgeDemandRoofSyntax DotWilkenBridgePositiveCanonicalDemand
open DotWilkenBridgeNativeResidualUsesEarlierWall (ordinary_cycle_wall_residual_is_earlier_wall)
open DotAnswerCoreWall (rel1)
open DotWilkenBridgePureLimitTail DotWilkenBridgePureTailReflection
open Wilken2021 (opow_logend tEnd_le logend)
open RnSerialCalibration (rows_le)
noncomputable section
set_option maxHeartbeats 2200000

open DotWilkenBridgeDemandRoofGeometry
theorem exact_weak_cycle_grid_roof_forces_room {R : Rows}
    (hR : presents (·≤2) false R) {a x y z s e r : O} {c : Nat}
    (PC : pattern 2 c) (C0 : ∀ t,PositiveCover c R 0 t ↔ r≤t)
    (AH : a≤nativeChainIndex 1) (E : IsEps a) (Exact : muVal R a=a^ω) (C : x∈CompI R a)
    (D : kappaVal R a∣x) (T : RoofTail R x y z s e)
    (Cover : PositiveCover c R z e) : Room R a r := by
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have M := Exact.trans (idx_power E).symm
  obtain ⟨L,DZ⟩ := exact_power_tail_second_grid_lower hR aA E M C D T.1
  have Kx := (laws hR).between (kappaVal_spec hR aA).2.1.1 C.1 C.2
  have Wall := (kappaVal_spec hR aA).2.1.2 ((laws hR).trans Kx T.2.2)
  have V : lhVal a<nuVal R a (idx a)+a*(a*ω+1)+a := by
    by_contra! H
    let v := nuVal R a (idx a)
    have Eq : liftChart R a v (a*(a*ω+2))=v+a*(a*ω+1)+a := by
      rw [←add_zero (a*(a*ω+2)),lift_mul_add (one_lt_of_eps E).pos,kappaVal_zero hR,add_zero,K]
      change v+a*(a*ω+2)=v+a*(a*ω+1)+a
      rw [add_assoc,←mul_add_one,add_assoc,one_add_one_eq_two]
    rw [←Eq] at H
    have V0 := (nuVal_mem_nuSet hR (one_lt_of_eps E) aA (admissible_epsilon E).2 M.ge).1.2
    have D := (chart_adjunction hR aA E V0).1 H
    exact (terminalCap_cycle_limit_exact_bounds hR aA E M.symm).2.not_ge D
  have ZE := (T.1.2.2.1.trans T.2.1).le
  rw [M,K] at L
  have EB : e<z+kappaVal R a :=
    (Wall.trans_lt (V.trans_le (add_le_add_left L a))).trans_eq (by rw [K])
  have CV := (positive_cover_residual_cell hR aA E DZ ZE EB PC).1 Cover
  have R := (C0 (e-z)).1 CV
  have EA0 := (add_lt_add_iff_left z).1 ((Ordinal.add_sub_cancel_of_le ZE).trans_lt EB)
  refine ⟨(R.trans_lt EA0).trans_eq K,?_⟩
  have H : z+r≤e := ((add_le_add_iff_left z).2 R).trans_eq (Ordinal.add_sub_cancel_of_le ZE)
  exact (by simpa only [offset,←add_assoc] using (add_le_add_left L r).trans (H.trans Wall))

theorem weak_room_has_canonical_crest {R : Rows}
    (hR : presents (·≤2) false R) {a r : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (M : a^ω≤muVal R a) (RM : Room R a r) (RP : 1<r) :
    let v := nuVal R a (idx a)
    let z := v+a*(a*ω+1)
    ∃ y s, v+a≤y ∧ kappaVal R a∣z ∧
      RoofTail R v y z s (v+offset a r) := by
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := a1.pos
  have I : idx a≤muVal R a := (idx_power E).trans_le M
  let v := nuVal R a (idx a)
  let q := a*ω
  let y := v+a*q
  let z := v+a*(q+1)
  let s := z+1
  let e := z+r
  have V := nuVal_mem_nuSet hR a1 aA ai I
  have vx : 0<v := ap.trans_le (K.symm.trans_le V.1.1)
  have qp : 0<q := mul_pos ap omega0_pos
  have vy : v<y := lt_add_of_pos_right _ (mul_pos ap qp)
  have yz : y<z := (add_lt_add_iff_left _).2 ((isNormal_mul_right ap).strictMono (lt_add_one q))
  have se : s<e := (add_lt_add_iff_left _).2 RP
  have xb : e∈blockJBar R a (idx a) := by
    simpa only [offset,←add_assoc] using room_point_in_bar hR aA E K I RM le_rfl
  have zb := bar_bounds xb ((vy.trans yz).le) ((lt_add_one z).trans se).le
  have yb := bar_bounds xb vy.le (yz.trans ((lt_add_one z).trans se)).le
  have sb := bar_bounds xb (vy.trans (yz.trans (lt_add_one z))).le se.le
  have Ry := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2
    ⟨yb,dvd_add V.2.1 (K.symm ▸ dvd_mul_right a q)⟩
  have Rz := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2
    ⟨zb,dvd_add V.2.1 (K.symm ▸ dvd_mul_right a (q+1))⟩
  obtain ⟨_,LR,_⟩ := relative_first_cycle_limit_exact_lh E
  simp only [relative_first_cycle_limit_ordinal E] at LR
  have S' : v+kappaVal R a*(q+1)+1∈blockJBar R a (idx a) := by simpa only [K] using sb
  have T := (native_grid_to_residual hR aA E I (i:=q) qp (a1.trans_eq K.symm) S').1.2
  have RS : R 1 y s := by
    rw [show kIndex (1:O)=1 from by simpa using kIndex_nat 1,mul_add_one] at T
    simpa only [K] using T LR.1
  have Re : R 1 v e := bar_rowone hR a1 aA ai I xb
  have W : v+a≤y := (add_le_add_iff_left _).2 (by
    conv_lhs => rw [←mul_one a]
    exact (isNormal_mul_right ap).monotone (one_le_iff_pos.2 qp))
  refine ⟨y,s,W,dvd_add V.2.1 (K.symm ▸ dvd_mul_right a (q+1)),?_⟩
  have Out : RoofTail R v y z s e := ⟨⟨vy,yz,lt_add_one z,Ry,Rz,RS⟩,se,Re⟩
  simpa only [offset,←add_assoc] using Out


theorem weak_head_promotes_into_canonical_demand {R : Rows}
    (hR : presents (·≤2) false R) {c : Nat} {P : RoofPredicate} {a b r : O}
    (PC : pattern 2 c) (D0 : ∀ t,PositiveCover c R 0 t ↔ r≤t) (RP : 1<r)
    (XP : ∀ R,Ex R (P R)) (PP : ∀ R x e,P R x e→x<e) (TP : Transports P)
    (AH : a≤nativeChainIndex 1) (E : IsEps a) (M : a^ω≤muVal R a) (RM : Room R a r) (CA : b<a) (H : Head P R 0 b) :
    Head (DemandFrame P (PositiveCover c)) R 0 (nuVal R a (idx a)+offset a r) := by
  obtain ⟨y,s,Y,DZ,T⟩ := weak_room_has_canonical_crest hR AH E M RM RP
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have I := (idx_power E).trans_le M
  let v := nuVal R a (idx a)
  let z := v+a*(a*ω+1)
  let e := z+r
  have ZE : z≤e := le_self_add
  have EB : e<z+kappaVal R a := (add_lt_add_iff_left z).2 (RM.1.trans_eq K.symm)
  have Residual : e-z=r := by
    have J := Ordinal.add_sub_cancel_of_le ZE
    exact ((add_le_add_iff_left z).1 J.le).antisymm ((add_le_add_iff_left z).1 J.ge)
  have GP := (positive_cover_residual_cell hR aA E DZ ZE EB PC).2 ((D0 _).2 (by rw [Residual]))
  have V := nuVal_mem_nuSet hR a1 aA ai I
  obtain ⟨j,J⟩ := V.2.1
  have Row (p q : O) (P : 0<p) (PQ : p≤q) (Q : q≤b) :
      (R 1 (v+p) (v+q) ↔ R 1 p q) ∧ (R 2 (v+p) (v+q) ↔ R 2 p q) := by
    dsimp only [v]
    rw [J]
    exact smallInterval_recurrence hR a1 aA ai j p q P PQ ((Q.trans CA.le).trans_eq K.symm)
  have HP : Head P R v (v+b) := by
    change (rootedLeaf P a a1.pos XP PP).head R v (v+b)
    simpa only [add_zero] using rooted_leaf_positive_transport a1.pos XP PP TP R (v+·) 0 b
      (fun _ _ L=>(add_lt_add_iff_left _).2 L) Row H
  refine ⟨v,a1.pos.trans_le (K.symm.trans_le V.1.1),y,z,s,T,⟨v+b,HP,
    ((add_lt_add_iff_left _).2 CA).trans_le Y⟩,?_⟩
  simpa only [offset,←add_assoc] using GP


#print axioms exact_weak_cycle_grid_roof_forces_room
#print axioms weak_room_has_canonical_crest
#print axioms weak_head_promotes_into_canonical_demand
end
end LogicUnity.CrossRepo.DotWilkenBridgeWeakCycleDemandGeometry
