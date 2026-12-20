import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomFrame
import LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictFull
import LogicUnity.CrossRepo.DotWilkenBridgeAfterRestartAnchor

namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomFrameNormal
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open RnDepthTwo (Ex)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeVariableRoofSyntax DotWilkenBridgeVariableRoofGeometry
open DotWilkenBridgeStackedRoofSyntax DotWilkenBridgeLimitRoofHead
open DotWilkenBridgeWeakCycleOrder DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeWideTailGeometry DotWilkenBridgeWideRestartSeed
open DotWilkenBridgeWideHeadCells DotWilkenBridgeAfterRestartAnchor
open DotWilkenBridgePacketDescent
open DotWilkenBridgeStackedRoofGeometry (Cell)
open DotWilkenBridgeNativeCellFold (in_bar_lower bar_bounds)
open DotWilkenBridgeSignedPacketRoof (signed_payload_compresses_below_epsilon_base)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeStrictRoomFrame DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOrder
open DotWilkenBridgeLimitStrictGrid DotWilkenBridgeDemandRoofGeometry DotWilkenBridgePositiveCanonicalDemand
open DotWilkenBridgeFiniteStrictFrame
open RnSerialCalibration (rows2_rows1)
open Proofs.N61
noncomputable section
set_option maxHeartbeats 2300000

theorem strict_demand_frame_normalizes {R : Rows}
    (hR : presents (·≤2) false R) {u e r0 : O} {P : RoofPredicate} {c : Nat}
    (PC : pattern 2 c) (Demand : ∀ t,PositiveCover c R 0 t ↔ r0≤t)
    (HP : Transports P) (BP : ∀ R x e,P R x e → WeakBare R x e)
    (B : e<nativeChainIndex 1) (H : Head (StrictDemandFrame P (PositiveCover c)) R u e) :
    ∃ a<e,StrictCycle R a ∧ (muVal R a=restartIndex a → RestartRoom R a r0) ∧ (∃ x y,u<x ∧ y<e ∧ R 2 x y ∧ Cell R x y a) ∧
      ∃ t<a,Head P R 0 t := by
  obtain ⟨x,U,⟨h,F,PCover⟩,Rxe⟩ := H
  obtain ⟨⟨y,z,s,T,⟨p,⟨r,XR,J⟩,PY⟩,_⟩,Rdh⟩ := F
  have he := positive_cover_bounds PC PCover
  have WT : WeakRoof R x y z s e := ⟨T.1,T.2.1.le.trans he,Rxe⟩
  obtain ⟨a,AH,E,d,DX,L,C,D,EL,EW⟩ := normalize_weak_roof_below_three_chain hR e B WT
  have TX := weakRoof_map (f:=fun t : O=>t-d) WT L
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have YE := TX.1.2.1.trans (TX.1.2.2.1.trans_le TX.2.1)
  have aE := ((le_kappaVal hR aA).trans C.1).trans_lt (TX.1.1.trans YE |>.trans_le EL)
  obtain ⟨i,I,BX⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 C
  have VV := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2 ⟨BX,D⟩
  have YH : y-d<nativeChainIndex 1 :=
    (YE.trans_le EL).trans B
  have V : nuVal R a i=x-d := (in_bar_lower BX).antisymm (le_of_not_gt fun X=>
    no_proper_three_chain_below_native_first_host hR YH X TX.1.1 VV TX.1.2.2.2.1)
  have XT : x≤e := (T.1.1.trans (T.1.2.1.trans (T.1.2.2.1.trans (T.2.1.trans_le he)))).le
  have Xh := (T.1.1.trans (T.1.2.1.trans (T.1.2.2.1.trans T.2.1))).le
  have Rn := (L x h le_rfl XT Xh he).2.2.2 Rdh
  have sh := (L s h (T.1.1.trans (T.1.2.1.trans T.1.2.2.1)).le
    (T.2.1.le.trans he) Xh he).1.2 T.2.1
  have Pen : BeyondCyclePat R (nuVal R a i) (y-d) (z-d) (s-d) (h-d) := by
    obtain ⟨⟨xy,yz,zs,Ry,Rz,Rys⟩,se,Re⟩ := TX
    exact V.symm ▸ ⟨xy,yz,zs,sh,Ry,Rz,Rn,Rys⟩
  have Strict := grid_pentagon_forces_strict_cycle hR aA E I
    ⟨y-d,z-d,s-d,Pen,rows2_rows1 hR Pen.2.2.2.2.2.2.1⟩
  have RM (M : muVal R a=restartIndex a) : RestartRoom R a r0 := by
    let G (w : O) := (rowTwo_nuVal_iff_mem_bar_dvd (x:=w) hR a1 aA ai I).1
    have JY := (G _ Pen.2.2.2.2.1).2
    have JZ := (G _ Pen.2.2.2.2.2.1).2
    have JH := (G _ Pen.2.2.2.2.2.2.1)
    have IE := (I.eq_of_not_lt fun LT=>no_pentagon_in_bar_below_strict_successor
      hR aA E M LT Pen JH.1 JY JZ JH.2).trans M
    have H0 := pentagon_top_ge_local_grid hR Pen aA E I JH.1 JY JZ JH.2
    rw [IE,K] at H0
    have End := exact_restart_wall_before_next_cell hR AH.le E M
    have Bounds : e-d<(h-d)+kappaVal R a := by
      rw [K]
      exact EW.trans_lt (End.trans_le (add_le_add_left H0 _))
    have HEd : h-d≤e-d := L.le Xh he le_rfl
    have Trans : PositiveCover c R (h-d) (e-d) := positive_cover_transports hR PC PCover
      (fun p q P Q F=>(L p q (Xh.trans P) (Q.le.trans F)
        (Xh.trans (P.trans Q.le)) F).1.2 Q)
      (fun p q P Q F=>⟨(L p q (Xh.trans P) (Q.trans F)
        (Xh.trans (P.trans Q)) F).2.1.2,
        (L p q (Xh.trans P) (Q.trans F) (Xh.trans (P.trans Q)) F).2.2.2⟩)
    have D0 := (Demand _).1 ((positive_cover_residual_cell hR aA E JH.2 HEd Bounds PC).1 Trans)
    have A1 : (e-d)-(h-d)<kappaVal R a :=
      (add_lt_add_iff_left _).1 ((Ordinal.add_sub_cancel_of_le HEd).trans_lt Bounds)
    have A2 : h-d+r0≤e-d :=
      ((add_le_add_iff_left _).2 D0).trans_eq (Ordinal.add_sub_cancel_of_le HEd)
    exact ⟨(D0.trans_lt A1).trans_eq K,(add_le_add_left H0 r0).trans (A2.trans EW)⟩
  have Y := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).1 (V.symm ▸ TX.1.2.2.2.1)).1
  have ye := T.1.2.1.trans (T.1.2.2.1.trans (T.2.1.trans_le he))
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
  exact ⟨a,aE,⟨AH.le,E,Strict⟩,RM,⟨x,y,U,ye,T.1.2.2.2.1,Cell⟩,_,(FB _ rp'.le le_rfl).2.trans_eq K,
    _,(FB _ le_rfl rp'.le).1,W⟩

#print axioms strict_demand_frame_normalizes
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomFrameNormal
