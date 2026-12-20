import LogicUnity.CrossRepo.DotWilkenBridgeWeakCycleDemandGeometry
import LogicUnity.CrossRepo.DotWilkenBridgeWideTailGeometry

namespace LogicUnity.CrossRepo.DotWilkenBridgeWeakCycleDemandNormal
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

open DotWilkenBridgeWeakCycleOrder DotWilkenBridgeWeakCycleDemandGeometry
open DotWilkenBridgeWideTailGeometry
theorem weak_demand_frame_normalizes {R : Rows}
    (hR : presents (·≤2) false R) {c : Nat} {r u e : O} {P : RoofPredicate}
    (PC : pattern 2 c) (D0 : ∀ t,PositiveCover c R 0 t ↔ r≤t)
    (HP : Transports P) (BP : ∀ R x e,P R x e → WeakBare R x e)
    (B : e<nativeChainIndex 1) (H : Head (DemandFrame P (PositiveCover c)) R u e) :
    ∃ a<e,WeakCycle R a ∧ (muVal R a=a^ω → Room R a r) ∧ (∃ x y,u<x ∧ y<e ∧ R 2 x y ∧ Cell R x y a) ∧
      ∃ t<a,Head P R 0 t := by
  obtain ⟨x,U,y,z,s,T,⟨p,⟨r,XR,J⟩,PY⟩,GapOld⟩ := H
  have WT : WeakRoof R x y z s e := ⟨T.1,T.2.1.le,T.2.2⟩
  obtain ⟨a,AH,E,d,DX,L,C,D,EL,EW⟩ := normalize_weak_roof_below_three_chain hR e B WT
  have TX := roofTail_map (f:=fun t : O=>t-d) T L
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
  have AC : WeakCycle R a := ⟨AH.le,E,(idx_power E).symm.trans_le
    ((grid_root_pure_limit_tail_gate hR aA E).2 ⟨x-d,C,D,y-d,z-d,s-d,TX.1⟩)⟩
  have RM (EQ : muVal R a=a^ω) := exact_weak_cycle_grid_roof_forces_room hR PC D0 AH.le E EQ C D TX CoverNew
  have YE := TX.1.2.1.trans (TX.1.2.2.1.trans TX.2.1)
  have aE := ((le_kappaVal hR aA).trans C.1).trans_lt (TX.1.1.trans YE |>.trans_le EL)
  obtain ⟨i,I,BX⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 C
  have VV := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2 ⟨BX,D⟩
  have YH : y-d<nativeChainIndex 1 :=
    (YE.trans_le EL).trans B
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
  have Cell := wide_normalized_grid_tail_supplies_cell hR B AH E WT DX L C D EL
  exact ⟨a,aE,AC,RM,⟨x,y,U,ye,T.1.2.2.2.1,Cell⟩,_,(FB _ rp'.le le_rfl).2.trans_eq K,
    _,(FB _ le_rfl rp'.le).1,W⟩

#print axioms weak_demand_frame_normalizes
end
end LogicUnity.CrossRepo.DotWilkenBridgeWeakCycleDemandNormal
