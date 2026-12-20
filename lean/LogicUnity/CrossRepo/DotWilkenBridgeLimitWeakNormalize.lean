import LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakLayer
import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomFrame
import LogicUnity.CrossRepo.DotWilkenBridgeSecondStrictFull
import LogicUnity.CrossRepo.DotWilkenBridgeAfterRestartAnchor

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakNormalize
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
open DotWilkenBridgeLimitWeakLayer
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan
open DotWilkenBridgeUniformRestartSuccessor RnKappaIndex
open DotWilkenBridgeNativeCycleLimitRoom
noncomputable section

structure LayerNormal (R : Rows) (n : ℕ) (u x y z s d e : O) where
  a : O
  shift : O
  ξ : O
  base_lt : a<e
  phase : PhaseCycle R n a
  local_iso : LocalIso R x e (·-shift)
  endpoint : e-shift≤lhVal a
  end_le : e-shift≤e
  start : nuVal R a ξ=x-shift
  admitted : ξ≤muVal R a
  fan : GridFan R (nuVal R a ξ) (y-shift) (z-shift) (s-shift) n (d-shift)
  cell : ∃ p q,u<p ∧ q<e ∧ R 2 p q ∧ Cell R p q a

theorem normalized_layer_fan {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {u x y z s d e : O} (B : e<nativeChainIndex 1) (U : u<x)
    (F : GridFan R x y z s n d) (de : d≤e) (Re : R 1 x e) :
    Nonempty (LayerNormal R n u x y z s d e) := by
  obtain ⟨b,bD,⟨xy,yz,zs,sb,Ry,Rz,Rb,Rs⟩⟩ := F.core
  have WT : WeakRoof R x y z s e := ⟨⟨xy,yz,zs,Ry,Rz,Rs⟩,sb.le.trans (bD.trans de),Re⟩
  obtain ⟨a,AH,E,k,DX,L,C,D,EL,EW⟩ := normalize_weak_roof_below_three_chain hR e B WT
  have TX := weakRoof_map (f:=fun t : O=>t-k) WT L
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have YE := TX.1.2.1.trans (TX.1.2.2.1.trans_le TX.2.1)
  have aE := ((le_kappaVal hR aA).trans C.1).trans_lt (TX.1.1.trans YE |>.trans_le EL)
  obtain ⟨i,I,BX⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 C
  have VV := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2 ⟨BX,D⟩
  have YH : y-k<nativeChainIndex 1 := (YE.trans_le EL).trans B
  have V : nuVal R a i=x-k := (in_bar_lower BX).antisymm (le_of_not_gt fun X=>
    no_proper_three_chain_below_native_first_host hR YH X TX.1.1 VV TX.1.2.2.2.1)
  obtain ⟨S,_,_,_,_,_,Bounds,Map⟩ := F.support
  have PF : GridFan R (x-k) (y-k) (z-k) (s-k) n (d-k) :=
    Map (·-k)
      (fun p P q Q X=>(L p q (Bounds p P).1 ((Bounds p P).2.trans de)
        (Bounds q Q).1 ((Bounds q Q).2.trans de)).1.2 X)
      (fun p P q Q _ X=>(L p q (Bounds p P).1 ((Bounds p P).2.trans de)
        (Bounds q Q).1 ((Bounds q Q).2.trans de)).2.1.2 X)
      (fun p P q Q _ X=>(L p q (Bounds p P).1 ((Bounds p P).2.trans de)
        (Bounds q Q).1 ((Bounds q Q).2.trans de)).2.2.2 X)
  have Fan : GridFan R (nuVal R a i) (y-k) (z-k) (s-k) n (d-k) := V.symm ▸ PF
  have Cell0 := wide_normalized_grid_tail_supplies_cell hR B AH E WT DX L C D EL
  exact ⟨⟨a,k,i,aE,⟨AH.le,E,fan_forces_phase hR aA E I Fan⟩,L,EW,EL,V,I,Fan,
    ⟨x,y,U,yz.trans (zs.trans (sb.trans_le (bD.trans de))),Ry,Cell0⟩⟩⟩

theorem normalized_layer_payload {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {u x y z s d e : O} (B : e<nativeChainIndex 1)
    (N : LayerNormal R n u x y z s d e) {P : RoofPredicate}
    (HP : Transports P) (BP : ∀ R x e,P R x e → WeakBare R x e) :
    y≤e → BelowHead P R x y → ∃ t<N.a,Head P R 0 t := by
  rintro yE ⟨p,⟨r,XR,J⟩,PY⟩
  let a := N.a
  let i := N.ξ
  let k := N.shift
  have L := N.local_iso
  obtain ⟨AH,E,_⟩ := N.phase
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨f,FD,xy,yz,zs,sf,Ry,Rz,Rd,Rs⟩ := N.fan.core
  have XY : x<y := by
    exact XR.trans ((weak_bare_lt (BP _ _ _ J)).trans PY)
  have ye : y-k≤e-k := L.le XY.le yE le_rfl
  have pe := PY.le.trans yE
  have rp := weak_bare_lt (BP _ _ _ J)
  have r' : x-k<r-k := (L x r le_rfl (XY.le.trans yE) XR.le (rp.le.trans pe)).1.2 XR
  have py' : p-k<y-k := (L p y (XR.trans rp).le pe XY.le yE).1.2 PY
  have rp' : r-k<p-k := (L r p XR.le (rp.le.trans pe) (XR.trans rp).le pe).1.2 rp
  have B' : P R (r-k) (p-k) := HP J
    (fun l m P Q U=>(L l m (XR.le.trans P) (Q.le.trans (U.trans pe))
      (XR.le.trans (P.trans Q.le)) (U.trans pe)).1.2 Q)
    (fun l m P Q U=>⟨(L l m (XR.le.trans P) (Q.trans (U.trans pe))
      (XR.le.trans (P.trans Q)) (U.trans pe)).2.1.2,
      (L l m (XR.le.trans P) (Q.trans (U.trans pe))
        (XR.le.trans (P.trans Q)) (U.trans pe)).2.2.2⟩)
  have Y := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai N.admitted).1 Ry).1
  have VH : y-k<nativeChainIndex 1 := ye.trans_lt (N.end_le.trans_lt B)
  obtain ⟨y',z',s',T'⟩ := BP _ _ _ B'
  have DY : ¬kappaVal R a∣(r-k) := by
    intro Dr
    have BR := bar_bounds Y (N.start.trans_le r'.le) (rp'.trans py').le
    have Rr := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai N.admitted).2 ⟨BR,Dr⟩
    have Y' : y'<nativeChainIndex 1 :=
      (T'.1.2.1.trans (T'.1.2.2.1.trans_le T'.2.1)).trans (py'.trans VH)
    exact no_proper_three_chain_below_native_first_host hR Y' (N.start.trans_lt r') T'.1.1 Rr T'.1.2.2.2.1
  obtain ⟨g,GB,G⟩ := signed_payload_compresses_below_epsilon_base hR aA E DY
    (weak_bare_row (BP _ _ _ B'))
  have W := HP B'
    (fun l m P Q U=>(G l m P (Q.le.trans U) (P.trans Q.le) U).1.2 Q)
    (fun l m P Q U=>⟨(G l m P (Q.trans U) (P.trans Q) U).2.1.2,
      (G l m P (Q.trans U) (P.trans Q) U).2.2.2⟩)
  exact ⟨_,(GB _ rp'.le le_rfl).2.trans_eq K,_,(GB _ le_rfl rp'.le).1,W⟩

theorem normalized_layer_residual {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {u x y z s d e r0 : O} {c : Nat} (PC : pattern 2 c)
    (Demand : ∀ t,PositiveCover c R 0 t ↔ r0≤t) (de : d≤e) (xd : x≤d)
    (N : LayerNormal R n u x y z s d e) (G : PositiveCover c R d e)
    (M : muVal R N.a=phaseIndex N.a n) : PhaseRoom R N.a n r0 := by
  let a := N.a
  let k := N.shift
  let i := N.ξ
  have L := N.local_iso
  obtain ⟨AH,E,_⟩ := N.phase
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have IE := (N.admitted.eq_of_not_lt fun LT=>phase_fan_not_nonterminal_at_small_cap
    hR AA E M.le LT N.fan).trans M
  have GD := fan_top_grid_lower hR AA E N.admitted N.fan
  rw [IE,K] at GD
  have Lower : phaseCrest R a n≤d-k := GD
  have End := phase_wall_before_next_cell hR AH E M
  have Bound : e-k<(d-k)+kappaVal R a := by
    rw [K]
    exact N.endpoint.trans_lt (End.trans_le (add_le_add_left Lower a))
  have HEd : d-k≤e-k := L.le xd de le_rfl
  have Trans : PositiveCover c R (d-k) (e-k) := positive_cover_transports hR PC G
    (fun p q P Q F=>(L p q (xd.trans P) (Q.le.trans F)
      (xd.trans (P.trans Q.le)) F).1.2 Q)
    (fun p q P Q F=>⟨(L p q (xd.trans P) (Q.trans F)
      (xd.trans (P.trans Q)) F).2.1.2,
      (L p q (xd.trans P) (Q.trans F) (xd.trans (P.trans Q)) F).2.2.2⟩)
  have DD := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai N.admitted).1 N.fan.last_edge).2
  have D0 := (Demand _).1 ((positive_cover_residual_cell hR AA E DD HEd Bound PC).1 Trans)
  have A1 : (e-k)-(d-k)<kappaVal R a :=
    (add_lt_add_iff_left _).1 ((Ordinal.add_sub_cancel_of_le HEd).trans_lt Bound)
  have A2 : d-k+r0≤e-k :=
    ((add_le_add_iff_left _).2 D0).trans_eq (Ordinal.add_sub_cancel_of_le HEd)
  exact ⟨(D0.trans_lt A1).trans_eq K,(add_le_add_left Lower r0).trans (A2.trans N.endpoint)⟩

#print axioms normalized_layer_fan
#print axioms normalized_layer_payload
#print axioms normalized_layer_residual
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakNormalize
