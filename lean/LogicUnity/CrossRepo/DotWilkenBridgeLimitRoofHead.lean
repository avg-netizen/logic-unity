import LogicUnity.CrossRepo.DotWilkenBridgeFirstOrdinaryLimitFull
import LogicUnity.CrossRepo.DotWilkenBridgePacketDescent

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitRoofHead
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
noncomputable section
set_option maxHeartbeats 2200000

def RoofTail (R : Rows) (x y z s e : O) : Prop := Tail4 R x y z s ∧ s<e ∧ R 1 x e

def LimitHead (R : Rows) (u e : O) : Prop := ∃ x y z s, u<x ∧ RoofTail R x y z s e

theorem roofTail_map {R : Rows} {x y z s e : O} {f : O→O}
    (T : RoofTail R x y z s e) (L : LocalIso R x e f) :
    RoofTail R (f x) (f y) (f z) (f s) (f e) := by
  obtain ⟨⟨X,Y,Z,R1,R2,R3⟩,S,R4⟩ := T
  have Yx := X.le
  have Zx := X.le.trans Y.le
  have Sx := Zx.trans Z.le
  have Se := S.le
  have Ze := Z.le.trans Se
  have Ye := Y.le.trans Ze
  have Xe := X.le.trans Ye
  obtain ⟨X',_,R1'⟩ := L x y le_rfl Xe Yx Ye
  obtain ⟨Y',_,_⟩ := L y z Yx Ye Zx Ze
  obtain ⟨Z',_,_⟩ := L z s Zx Ze Sx Se
  obtain ⟨S',_,_⟩ := L s e Sx Se Xe le_rfl
  exact ⟨⟨X'.2 X,Y'.2 Y,Z'.2 Z,R1'.2 R1,(L x z le_rfl Xe Zx Ze).2.2.2 R2,
    (L y s Yx Ye Sx Se).2.1.2 R3⟩,S'.2 S,(L x e le_rfl Xe Xe le_rfl).2.1.2 R4⟩

private def matrixHead : Matrix :=
  .conj (.neg (.le 0 5))
  (.conj (.neg (.le 1 0))
  (.conj (.neg (.le 2 1))
  (.conj (.neg (.le 3 2))
  (.conj (.neg (.le 4 3))
  (.conj (.row 2 0 1)
  (.conj (.row 2 0 2)
  (.conj (.row 1 1 3) (.row 1 0 4))))))))

theorem limit_head_ex {R : Rows} : Ex R (LimitHead R) := by
  refine ⟨4,matrixHead,by simp [matrixHead,Matrix.inScope],?_⟩
  intro u e
  constructor
  · rintro ⟨x,y,z,s,UX,⟨XY,YZ,ZS,RY,RZ,RS⟩,SE,RE⟩
    let v (i : Nat) : O :=
      if i=0 then x else if i=1 then y else if i=2 then z else if i=3 then s else if i=4 then e else u
    refine ⟨v,?_,by simp [v],by simp [v],?_⟩
    · intro i I
      interval_cases i <;> simp [v]
      · exact (XY.trans (YZ.trans (ZS.trans SE))).le
      · exact (YZ.trans (ZS.trans SE)).le
      · exact (ZS.trans SE).le
      · exact SE.le
    · simpa [matrixHead,Matrix.eval,v,not_le] using ⟨UX,XY,YZ,ZS,SE,RY,RZ,RS,RE⟩
  · rintro ⟨v,_,Ev,Uv,H⟩
    simp only [Nat.reduceAdd] at Uv
    have T : u<v 0 ∧ v 0<v 1 ∧ v 1<v 2 ∧ v 2<v 3 ∧ v 3<e ∧
        R 2 (v 0) (v 1) ∧ R 2 (v 0) (v 2) ∧ R 1 (v 1) (v 3) ∧ R 1 (v 0) e := by
      simpa only [matrixHead,Matrix.eval,Ev,Uv,not_le,show (2:Nat)≤2 by decide,
        show (1:Nat)≤2 by decide,true_and] using H
    obtain ⟨UX,XY,YZ,ZS,SE,R1,R2,R3,R4⟩ := T
    exact ⟨v 0,v 1,v 2,v 3,UX,⟨XY,YZ,ZS,R1,R2,R3⟩,SE,R4⟩

def limitRoofLeaf : Leaf where
  level := G ω
  positive := (one_lt_of_eps (DotWilkenBridgeNativeSecondTower.G_eps ω)).pos
  head := LimitHead
  ex := fun _=>limit_head_ex
  lt := by
    rintro R u e ⟨x,y,z,s,UX,⟨XY,YZ,ZS,_,_,_⟩,SE,_⟩
    exact UX.trans (XY.trans (YZ.trans (ZS.trans SE)))
  mono := by
    rintro R l u e H ⟨x,y,z,s,UX,T⟩
    exact ⟨x,y,z,s,H.trans_lt UX,T⟩

theorem limit_roof_transports : PositiveTransport limitRoofLeaf := by
  rintro R f u e F Row ⟨x,y,z,s,UX,⟨XY,YZ,ZS,R1,R2,R3⟩,SE,R4⟩
  have X := UX
  have Y := UX.trans XY
  exact ⟨f x,f y,f z,f s,F UX,
    ⟨F XY,F YZ,F ZS,(Row x y X XY.le (YZ.trans (ZS.trans SE)).le).2.2 R1,
    (Row x z X (XY.trans YZ).le (ZS.trans SE).le).2.2 R2,
    (Row y s Y (YZ.trans ZS).le SE.le).1.2 R3⟩,F SE,(Row x e X
      (XY.trans (YZ.trans (ZS.trans SE))).le le_rfl).1.2 R4⟩

theorem room_two_supplies_genuine_roof_head {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (C : ExactCycle R a) (RM : Room R a 2) :
    LimitHead R 0 (nuVal R a (idx a)+offset a 2) := by
  obtain ⟨AB,E,M⟩ := C
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := a1.pos
  have I : idx a≤muVal R a := ((idx_power E).trans M.symm).le
  let v := nuVal R a (idx a)
  let q := a*ω
  let y := v+a*q
  let z := v+a*(q+1)
  let s := z+1
  let e := z+2
  have V := nuVal_mem_nuSet hR a1 aA ai I
  have vx : 0<v := ap.trans_le (K.symm.trans_le V.1.1)
  have qp : 0<q := mul_pos ap omega0_pos
  have vy : v<y := lt_add_of_pos_right _ (mul_pos ap qp)
  have yz : y<z := (add_lt_add_iff_left _).2 ((isNormal_mul_right ap).strictMono (lt_add_one q))
  have se : s<e := (add_lt_add_iff_left _).2 (by exact one_lt_two)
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
  have Ve := isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aA ai V.1 V.2.1 V.2.2
  have Re : R 1 v e := (laws hR).between Ve.1 (le_self_add.trans le_self_add)
    (by simpa only [offset,←add_assoc] using RM.2)
  have Out : LimitHead R 0 e := ⟨v,y,z,s,vx,⟨vy,yz,lt_add_one z,Ry,Rz,RS⟩,se,Re⟩
  simpa only [offset,←add_assoc] using Out

#print axioms limit_head_ex
#print axioms limit_roof_transports
#print axioms room_two_supplies_genuine_roof_head
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitRoofHead
