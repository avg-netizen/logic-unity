import LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictFull
import LogicUnity.CrossRepo.DotWilkenBridgeAfterRestartAnchor

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictFrame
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
noncomputable section
set_option maxHeartbeats 2300000

def StrictFrame (P : RoofPredicate) (R : Rows) (x e : O) : Prop :=
  Frame 0 P R x e ∧ R 2 x e

theorem strict_frame_ex {R : Rows} {P : RoofPredicate}
    (X : Ex R (Head P R)) : Ex R (StrictFrame P R) := by
  obtain ⟨n,m,Scope,Val⟩ := variable_frame_ex 0 X
  refine ⟨n,.conj m (.row 2 (n+1) n),⟨Scope,by simp [Matrix.inScope]⟩,?_⟩
  intro x e
  constructor
  · rintro ⟨F,R2⟩
    obtain ⟨f,U,E,X,V⟩ := (Val x e).1 F
    exact ⟨f,U,E,X,V,by simpa only [Matrix.eval,E,X] using (show 2≤2 ∧ R 2 x e from ⟨le_rfl,R2⟩)⟩
  · rintro ⟨f,U,E,X,V,R2⟩
    exact ⟨(Val x e).2 ⟨f,U,E,X,V⟩,by simpa only [Matrix.eval,E,X] using R2.2⟩

theorem strict_frame_transports {P : RoofPredicate} (F : Transports P)
    (Proper : ∀ R x e,P R x e→x≤e) : Transports (StrictFrame P) := by
  intro R x e f H L Row
  have XE : x<e := by
    obtain ⟨y,z,s,T,_,_⟩ := H.1
    exact T.1.1.trans (T.1.2.1.trans (T.1.2.2.1.trans T.2.1))
  exact ⟨frame_transports 0 F Proper H.1 L Row,(Row x e le_rfl XE.le le_rfl).2 H.2⟩

theorem strict_frame_bare {R : Rows} {P : RoofPredicate} {x e : O}
    (H : StrictFrame P R x e) : WeakBare R x e := by
  obtain ⟨y,z,s,T,_,_⟩ := H.1
  exact ⟨y,z,s,T.1,T.2.1.le,T.2.2⟩

theorem strict_frame_pentagon {R : Rows} {P : RoofPredicate} {x e : O}
    (H : StrictFrame P R x e) : RestartPentagon R x e := by
  obtain ⟨y,z,s,⟨⟨xy,yz,zs,Ry,Rz,Rys⟩,se,Re⟩,_,_⟩ := H.1
  exact ⟨y,z,s,⟨xy,yz,zs,se,Ry,Rz,H.2,Rys⟩,Re⟩

theorem strict_frame_normalizes {R : Rows}
    (hR : presents (·≤2) false R) {u e : O} {P : RoofPredicate}
    (HP : Transports P) (BP : ∀ R x e,P R x e → WeakBare R x e)
    (B : e<nativeChainIndex 1) (H : Head (StrictFrame P) R u e) :
    ∃ a<e,IsEps a ∧ a^ω<muVal R a ∧ (∃ x y,u<x ∧ y<e ∧ R 2 x y ∧ Cell R x y a) ∧
      ∃ t<a,Head P R 0 t := by
  obtain ⟨x,U,⟨y,z,s,T,⟨p,⟨r,XR,J⟩,PY⟩,GapOld⟩,Rx⟩ := H
  have WT : WeakRoof R x y z s e := ⟨T.1,T.2.1.le,T.2.2⟩
  obtain ⟨a,AH,E,d,DX,L,C,D,EL,EW⟩ := normalize_weak_roof_below_three_chain hR e B WT
  have TX := roofTail_map (f:=fun t : O=>t-d) T L
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have YE := TX.1.2.1.trans (TX.1.2.2.1.trans TX.2.1)
  have aE := ((le_kappaVal hR aA).trans C.1).trans_lt (TX.1.1.trans YE |>.trans_le EL)
  obtain ⟨i,I,BX⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 C
  have VV := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2 ⟨BX,D⟩
  have YH : y-d<nativeChainIndex 1 :=
    (YE.trans_le EL).trans B
  have V : nuVal R a i=x-d := (in_bar_lower BX).antisymm (le_of_not_gt fun X=>
    no_proper_three_chain_below_native_first_host hR YH X TX.1.1 VV TX.1.2.2.2.1)
  have XT : x≤e := (T.1.1.trans (T.1.2.1.trans (T.1.2.2.1.trans T.2.1))).le
  have Rn := (L x e le_rfl XT XT le_rfl).2.2.2 Rx
  have Pen : RestartPentagon R (x-d) (e-d) := by
    obtain ⟨⟨xy,yz,zs,Ry,Rz,Rys⟩,se,Re⟩ := TX
    exact ⟨y-d,z-d,s-d,⟨xy,yz,zs,se,Ry,Rz,Rn,Rys⟩,Re⟩
  have Strict := grid_pentagon_forces_strict_cycle hR aA E I (V.symm ▸ Pen)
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
  exact ⟨a,aE,E,Strict,⟨x,y,U,ye,T.1.2.2.2.1,Cell⟩,_,(FB _ rp'.le le_rfl).2.trans_eq K,
    _,(FB _ le_rfl rp'.le).1,W⟩

#print axioms strict_frame_ex
#print axioms strict_frame_normalizes
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictFrame
