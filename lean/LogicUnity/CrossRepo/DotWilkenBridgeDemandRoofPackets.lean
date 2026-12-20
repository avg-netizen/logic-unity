import LogicUnity.CrossRepo.DotWilkenBridgeDemandRoofGeometry

namespace LogicUnity.CrossRepo.DotWilkenBridgeDemandRoofPackets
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
open DotWilkenBridgeDemandRoofSyntax DotWilkenBridgePositiveCanonicalDemand DotWilkenBridgeDemandRoofGeometry
noncomputable section
set_option maxHeartbeats 2200000

theorem demand_frame_normalizes_to_donor_with_earlier_inner {R : Rows}
    (hR : presents (·≤2) false R) {c : Nat} {r u e : O} {P : RoofPredicate}
    (PC : pattern 2 c) (D0 : ∀ t,PositiveCover c R 0 t ↔ r≤t)
    (HP : Transports P) (BP : ∀ R x e,P R x e → WeakBare R x e)
    (B : e<FirstChartBeyondCycle R) (H : Head (DemandFrame P (PositiveCover c)) R u e) :
    ∃ a<e,ExactCycle R a ∧ Room R a r ∧ (∃ x y,u<x ∧ y<e ∧ R 2 x y ∧ Cell R x y a) ∧
      ∃ t<a,Head P R 0 t := by
  obtain ⟨x,U,y,z,s,T,⟨p,⟨r,XR,J⟩,PY⟩,GapOld⟩ := H
  obtain ⟨a,AB,E,d,DX,L,C,D,EL,EW⟩ := normalize_roof_tail hR e B T
  have TX := roofTail_map (f:=fun t : O=>t-d) T L
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have CoverNew : PositiveCover c R (z-d) (e-d) := by
    have XZ := (T.1.1.trans T.1.2.1).le
    exact positive_cover_transports hR PC GapOld (f:=fun t : O=>t-d)
      (fun p q P Q F=>(L p q (XZ.trans P) (Q.le.trans F)
        (XZ.trans (P.trans Q.le)) F).1.2 Q)
      (fun p q P Q F=>⟨(L p q (XZ.trans P) (Q.trans F)
        (XZ.trans (P.trans Q)) F).2.1.2,
        (L p q (XZ.trans P) (Q.trans F) (XZ.trans (P.trans Q)) F).2.2.2⟩)
  obtain ⟨AC,RM⟩ := canonical_demand_in_grid_roof_forces_room hR PC D0 AB E C D TX CoverNew
  have YE := TX.1.2.1.trans (TX.1.2.2.1.trans TX.2.1)
  have aE := ((le_kappaVal hR aA).trans C.1).trans_lt (TX.1.1.trans YE |>.trans_le EL)
  obtain ⟨i,I,BX⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 C
  have VV := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2 ⟨BX,D⟩
  have YH : y-d<nativeChainIndex 1 :=
    (YE.trans_le EL).trans (B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR))
  have V : nuVal R a i=x-d := (in_bar_lower BX).antisymm (le_of_not_gt fun X=>
    no_proper_three_chain_below_native_first_host hR YH X TX.1.1 VV TX.1.2.2.2.1)
  have Y := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).1 (V.symm ▸ TX.1.2.2.2.1)).1
  have ye := T.1.2.1.trans (T.1.2.2.1.trans T.2.1)
  have pe := (PY.trans ye).le
  have rp := weak_bare_lt (BP _ _ _ J)
  have r' : x-d<r-d := (L x r le_rfl (T.1.1.trans ye).le XR.le (rp.le.trans pe)).1.2 XR
  have py' : p-d<y-d := (L p y (XR.trans rp).le pe T.1.1.le ye.le).1.2 PY
  have rp' : r-d<p-d := (L r p XR.le (rp.le.trans pe) (XR.trans rp).le pe).1.2 rp
  have B' : P R (r-d) (p-d) := HP J
    (fun l m P LM Q=>(L l m (XR.le.trans P) (LM.le.trans (Q.trans pe))
      (XR.le.trans (P.trans LM.le)) (Q.trans pe)).1.2 LM)
    (fun l m P LM Q=>⟨(L l m (XR.le.trans P) (LM.trans (Q.trans pe))
      (XR.le.trans (P.trans LM)) (Q.trans pe)).2.1.2,
      (L l m (XR.le.trans P) (LM.trans (Q.trans pe))
        (XR.le.trans (P.trans LM)) (Q.trans pe)).2.2.2⟩)
  obtain ⟨y',z',s',T'⟩ := BP _ _ _ B'
  have DY : ¬kappaVal R a∣(r-d) := by
    intro Dr
    have BR := bar_bounds Y (V.trans_le r'.le) (rp'.trans py').le
    have Rr := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2 ⟨BR,Dr⟩
    have Y' : y'<nativeChainIndex 1 :=
      (T'.1.2.1.trans (T'.1.2.2.1.trans_le T'.2.1)).trans (py'.trans YH)
    exact no_proper_three_chain_below_native_first_host hR Y' (V.trans_lt r') T'.1.1 Rr T'.1.2.2.2.1
  obtain ⟨f,FB,F⟩ := signed_payload_compresses_below_epsilon_base hR aA E DY
    (weak_bare_row (BP _ _ _ B'))
  have W := HP B'
    (fun l m P Q U=>(F l m P (Q.le.trans U) (P.trans Q.le) U).1.2 Q)
    (fun l m P Q U=>⟨(F l m P (Q.trans U) (P.trans Q) U).2.1.2,
      (F l m P (Q.trans U) (P.trans Q) U).2.2.2⟩)
  have Cell := normalized_grid_tail_supplies_cell hR B AB E T DX L C D EL
  exact ⟨a,aE,AC,RM,⟨x,y,U,ye,T.1.2.2.2.1,Cell⟩,_,(FB _ rp'.le le_rfl).2.trans_eq K,
    _,(FB _ le_rfl rp'.le).1,W⟩

theorem head_promotes_into_canonical_demand {R : Rows}
    (hR : presents (·≤2) false R) {c : Nat} {P : RoofPredicate} {a b r : O}
    (PC : pattern 2 c) (D0 : ∀ t,PositiveCover c R 0 t ↔ r≤t) (RP : 1<r)
    (XP : ∀ R,Ex R (P R)) (PP : ∀ R x e,P R x e→x<e) (TP : Transports P)
    (C : ExactCycle R a) (RM : Room R a r) (CA : b<a) (H : Head P R 0 b) :
    Head (DemandFrame P (PositiveCover c)) R 0 (nuVal R a (idx a)+offset a r) := by
  obtain ⟨y,s,Y,DZ,T⟩ := room_has_canonical_named_crest hR C RM RP
  obtain ⟨AB,E,M⟩ := C
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have I := ((idx_power E).trans M.symm).le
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


#print axioms demand_frame_normalizes_to_donor_with_earlier_inner
#print axioms head_promotes_into_canonical_demand
end
end LogicUnity.CrossRepo.DotWilkenBridgeDemandRoofPackets
