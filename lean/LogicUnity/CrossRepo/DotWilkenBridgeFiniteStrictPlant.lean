import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictFrame
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictWall
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictAdvance

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictPlant
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnDepthTwo (Ex)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeSecondTower (G G_eps nextCheck_fixed)
open DotWilkenBridgeVariableRoofSyntax DotWilkenBridgeVariableRoofGeometry
open DotWilkenBridgeStackedRoofSyntax DotWilkenBridgeLimitRoofHead
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeStrictCycleReflection
open DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeWideSeedFamily DotWilkenBridgeWideHeadCells DotWilkenBridgeWideRestartSeed
open DotWilkenBridgeAfterRestartAnchor DotWilkenBridgeFiniteStrictFrame
open DotWilkenBridgeFiniteStrictIndex DotWilkenBridgeFiniteStrictWall
open DotWilkenBridgeFiniteStrictAdvance DotWilkenBridgeFiniteStrictClassification
open DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2300000

theorem plant_next_strict_anchor {R : Rows} (hR : presents (·≤2) false R) {base a : O}
    (M : IsLeast {b : O | NextStrictAfter R base b} a) (AH : a<nativeChainIndex 1)
    (Q : RestartAnchor R base) :
    ∃ P : RestartAnchor R a, WideHeadCell R P.pred a := by
  obtain ⟨BA,⟨_,E,Mu⟩,ST⟩ := M.1
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨b,BL,B0⟩ := Q.actual
  have BT : b<a := BL.trans_lt ((lhVal_lt_kappaVal_of_lt hR BA aA).trans_eq K)
  let q := (ω:O)^(a*ω+1)
  let v := nuVal R a q
  let d := v+kappaVal R a*(a*ω+2)
  obtain ⟨I,T,DL⟩ := native_actual_grid_pentagon hR aA E ((idx_power E).trans_lt ST)
  have DWall := DL.trans (nuVal_le_lh2_le_lhVal hR a1 aA ai I).2.1
  obtain ⟨y,z,s,⟨vy,yz,zs,sd,Ry,Rz,Rd,RS⟩,Re⟩ := T
  have VV := nuVal_mem_nuSet hR a1 aA ai I
  obtain ⟨j,J⟩ := VV.2.1
  have dy := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).1 Ry).2
  obtain ⟨k,L⟩ := dy
  have JK := (mul_lt_mul_iff_right₀ (native_kappa_gt_one hR aA E).pos).1
    (J.symm.trans_lt (vy.trans_eq L))
  have AY : v+a≤y := by
    have W := ((isNormal_mul_right (native_kappa_gt_one hR aA E).pos).monotone
      (add_one_le_of_lt JK)).trans_eq L.symm
    rw [mul_add_one,←J,K] at W
    exact W
  have Row (p q : O) (P : 0<p) (PQ : p≤q) (U : q≤b) :
      (R 1 (v+p) (v+q) ↔ R 1 p q) ∧ (R 2 (v+p) (v+q) ↔ R 2 p q) := by
    have J' : v=kappaVal R a*j := J
    rw [J']
    exact smallInterval_recurrence hR a1 aA ai j p q P PQ ((U.trans BT.le).trans_eq K.symm)
  have Proper (R : Rows) (x e : O) (T : Q.pred R x e) := weak_bare_lt (Q.bare R x e T)
  have Old : Head Q.pred R v (v+b) := by
    change (rootedLeaf Q.pred a a1.pos Q.ex Proper).head R v (v+b)
    simpa only [add_zero] using rooted_leaf_positive_transport a1.pos Q.ex Proper Q.moves R (v+·) 0 b
      (fun _ _ L=>(add_lt_add_iff_left _).2 L) Row B0
  have H : StrictFrame Q.pred R v d := by
    refine ⟨⟨y,z,s,⟨⟨vy,yz,zs,Ry,Rz,RS⟩,sd,Re⟩,
      ⟨v+b,Old,((add_lt_add_iff_left _).2 BT).trans_le AY⟩,?_⟩,Rd⟩
    simpa only [Gap,Nat.zero_add,Nat.cast_one] using (add_one_le_of_lt sd)
  have Out : Head (StrictFrame Q.pred) R 0 d :=
    ⟨v,a1.pos.trans_le (K.symm.trans_le VV.1.1),H⟩
  have Bounds (u e : O) (EH : e<nativeChainIndex 1) (T : Head (StrictFrame Q.pred) R u e) :
      ∃ t<e, a≤t ∧ ∃ x y,u<x ∧ y<e ∧ R 2 x y ∧ DotWilkenBridgeStackedRoofGeometry.Cell R x y t := by
    obtain ⟨t,TE,ET,ST,C,w,WT,W0⟩ := strict_frame_normalizes hR Q.moves Q.bare EH T
    have BT := (Q.least 0 w (WT.trans (TE.trans EH)) W0).trans WT
    exact ⟨t,TE,M.2 ⟨BT,⟨(TE.trans EH).le,ET,ST.le⟩,ST⟩,C⟩
  let U : RestartAnchor R a :=
    ⟨StrictFrame Q.pred,
      fun R=>strict_frame_ex (rooted_head_ex (Q.ex R) (fun _ _ H=>(Proper R _ _ H).le)),
      strict_frame_transports Q.moves (fun R _ _ H=>(Proper R _ _ H).le),
      fun _ _ _=>strict_frame_bare,
      fun u e EH T=>by obtain ⟨t,TE,AT,_⟩ := Bounds u e EH T; exact AT.trans_lt TE,
      d,DWall,Out⟩
  refine ⟨U,?_⟩
  intro u e EH T
  obtain ⟨t,TE,AT,x,y,X,Y,Rr,C⟩ := Bounds u e EH T
  exact ⟨x,y,t,X,Y,AT,Rr,C⟩

theorem next_strict_below_first_three_chain {R : Rows} (hR : presents (·≤2) false R) {base a : O}
    (M : IsLeast {b : O | NextStrictAfter R base b} a) : a<nativeChainIndex 1 := by
  have AH := M.1.2.1.1
  have E := M.1.2.1.2.1
  refine AH.lt_of_ne fun Eq=>?_
  have V := (next_strict_native_wall_exact hR M).1
  have W := (NativeMuFirstLevel.nativeChainIndex_one_data hR).2.1
  have L : (ω:O)^(a*ω+1)<HeightStopsTerminalCaps.nextEps a := by
    have H := HeightStopsTerminalCaps.lt_nextEps a
    have E' := HeightStopsTerminalCaps.nextEps_isEps a
    have P := (epsMult₁₉ E').1 H ((omega0_le_of_opow_self E).trans_lt H)
    exact ((isNormal_opow one_lt_omega0).strictMono
      ((NativeMuFirstLevel.eps_limit E' (one_lt_of_eps E').pos).add_one_lt P)).trans_eq E'
  exact L.ne (V.symm.trans (show muVal R a=HeightStopsTerminalCaps.nextEps a from Eq ▸ W))

theorem plant_next_strict_with_cofinal_wide_seed {R : Rows} (hR : presents (·≤2) false R)
    {base a : O} (M : IsLeast {b : O | NextStrictAfter R base b} a)
    (FB : G base=base) (SB : base^ω<muVal R base)
    (BSeed : Nonempty (WideSeed R base)) (Q : RestartAnchor R base) :
    Nonempty (RestartAnchor R a × WideSeed R a) := by
  have AH := next_strict_below_first_three_chain hR M
  have E := M.1.2.1.2.1
  obtain ⟨P,PC⟩ := plant_next_strict_anchor hR M AH Q
  obtain ⟨j,_,⟨e⟩⟩ := exists_weak_cycle_order R a
  let p : WeakCycleUpTo R a := ⟨base,M.1.1.le,M.1.1.le.trans AH.le,FB ▸ G_eps base,SB.le⟩
  have Equal := (weak_cycle_strict_iff_position_eq_base hR e p).1 SB
  have Cof (z : a.ToType) :
      ∃ b, max base (Ordinal.ToType.mk.symm z).1 < b ∧ b<a ∧ WeakCycle R b := by
    obtain ⟨b,B,BA,EB,C⟩ := strict_cycle_has_cofinal_donors hR AH.le E M.1.2.2
      (max base (Ordinal.ToType.mk.symm z).1) 0
      (max_lt M.1.1 (Ordinal.ToType.mk.symm z).2) (one_lt_of_eps E).pos
    exact ⟨b,B,BA,BA.le.trans AH.le,EB,C.elim le_of_lt (fun H=>H.1.ge)⟩
  let f (z : a.ToType) := (Cof z).choose
  have F (z : a.ToType) : max base (Ordinal.ToType.mk.symm z).1<f z ∧ f z<a ∧ WeakCycle R (f z) :=
    (Cof z).choose_spec
  let S (z : a.ToType) : WideSeed R (f z) := Classical.choice (by
    let b : WeakCycleUpTo R a := ⟨f z,(F z).2.1.le,(F z).2.2⟩
    have B : base≤(e b).1 := Equal.symm.trans_le (e.monotone (show p≤b from (show base≤f z from (le_max_left _ _).trans (F z).1.le)))
    have V := ordinary_branch_at_all_positions_between_stricts hR M FB SB BSeed ⟨Q⟩ e (e b) B
      (by simpa only [e.symm_apply_apply] using (F z).2.1)
    simpa only [e.symm_apply_apply] using V.2.1)
  obtain ⟨Next⟩ := wide_seed_from_arbitrary_family hR AH E PC P.ex
    (fun R x e H=>weak_bare_lt (P.bare R x e H)) P.moves (fun z=>(F z).2.1)
    (fun b B=>⟨Ordinal.ToType.mk ⟨b,B⟩,by
      have L : max base (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨b,B⟩)).1 < f (Ordinal.ToType.mk ⟨b,B⟩) :=
        (F (Ordinal.ToType.mk ⟨b,B⟩)).1
      simpa only [Ordinal.ToType.mk.symm_apply_apply] using (le_max_right base _).trans_lt L
      ⟩) S P.actual
  exact ⟨P,Next⟩

#print axioms plant_next_strict_anchor
#print axioms next_strict_below_first_three_chain
#print axioms plant_next_strict_with_cofinal_wide_seed
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictPlant
