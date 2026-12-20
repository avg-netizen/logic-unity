import LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartRawTest

namespace LogicUnity.CrossRepo.DotWilkenBridgeRawRestartCuts
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open DotWilkenBridgeSecondTowerTheta (point)
open DotWilkenBridgeNativeSecondTower (G G_normal)
open DotWilkenBridgeFirstRestartUpper
open DotWilkenBridgeRawTopComparison
open RnKappaRecursion RnKappaIndex DotWilkenHeight
open AnswerCoreFirstChainThreshold
noncomputable section

def RawRestartBelow (R : Rows) (s : O) : Prop :=
  ∃ x u v w : O, x<u ∧ u<v ∧ v+1<w ∧ w<s ∧
    R 2 x u ∧ R 2 x v ∧ R 2 x w ∧ R 1 u (v+1)

theorem raw_restart_below_iff_least_top {R : Rows} (hR : presents (·≤2) false R) (s : O) :
    RawRestartBelow R s ↔ beyondCycleValue<s := by
  constructor
  · rintro ⟨x,u,v,w,X,U,V,W,Ru,Rv,Rw,Ry⟩
    exact (beyondCycleValue_le_of_pat hR
      (show BeyondCyclePat R x u v (v+1) w from ⟨X,U,lt_add_one _,V,Ru,Rv,Rw,Ry⟩)).trans_lt W
  · intro L
    obtain ⟨x,u,v,y,w,P,E⟩ := exists_beyondCycle_of_value hR
    obtain ⟨X,U,V,W,Ru,Rv,Rw,Ry⟩ := P
    have D : v+1≤y := Order.add_one_le_of_lt V
    exact ⟨x,u,v,w,X,U,D.trans_lt W,E.trans_lt L,Ru,Rv,Rw,
      (laws hR).between Ry (U.trans (lt_add_one v)).le D⟩

theorem point_le_raw_carlson_top_iff_native_match {R : Rows}
    (hR : presents (·≤2) false R) :
    point≤beyondCycleValue ↔ FirstChartBeyondCycle R=point := by
  let b := FirstChartBeyondCycle R
  have V : lhVal b=beyondCycleValue := (firstChartBeyondCycle_muVal_eq hR).2.1
  have h := firstChartBeyondCycle_lt_nativeChainIndex_one hR
  have K : kappaVal R b=b := (firstChartBeyondCycle_is_native_wall hR).1
  have bA : b<A := (firstChartBeyondCycle_spec hR).1.1
  have P : b≤beyondCycleValue := K.symm.trans_le ((laws hR).le (kappaVal_spec hR bA).2.1.1) |>.trans_eq V
  refine ⟨?_,fun J=>J ▸ P⟩
  intro L
  by_contra J
  have B := (first_native_restart_le_point hR).lt_of_ne J
  by_cases U : point≤nativeChainIndex 1
  · have Q := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR U
      DotWilkenBridgeSecondTowerTheta.point_eps
    exact L.not_gt (V.symm.trans_lt
      ((lhVal_lt_kappaVal_of_lt hR B (U.trans_lt (nativeChainIndex_lt_A 1))).trans_eq Q))
  · have Q := (NativeMuFirstLevel.nativeChainIndex_one_data hR).1
    exact L.not_gt (V.symm.trans_lt
      (((lhVal_lt_kappaVal_of_lt hR h (nativeChainIndex_lt_A 1)).trans_eq Q).trans (lt_of_not_ge U)))

theorem native_match_iff_no_raw_restart_below_finite_cuts {R : Rows}
    (hR : presents (·≤2) false R) :
    FirstChartBeyondCycle R=point ↔ ∀ n : Nat, ¬RawRestartBelow R ((G^[n]) 0) := by
  rw [←point_le_raw_carlson_top_iff_native_match hR]
  have E : point=⨆ n : Nat,(G^[n]) 0 := by
    apply le_antisymm
    · change deriv G 0≤_
      rw [deriv_zero_right]
      exact nfp_le fun n=>Ordinal.le_iSup (fun k : Nat=>(G^[k]) 0) n
    · apply Ordinal.iSup_le
      intro n
      induction n with
      | zero => exact zero_le
      | succ n IH =>
        rw [Function.iterate_succ_apply']
        exact (G_normal.monotone IH).trans_eq (deriv_fp G_normal 0)
  constructor
  · intro L n J
    exact ((raw_restart_below_iff_least_top hR _).1 J).not_ge
      ((Ordinal.le_iSup (fun k : Nat=>(G^[k]) 0) n).trans (E ▸ L))
  · intro N
    rw [E]
    exact Ordinal.iSup_le fun n => le_of_not_gt fun J=>
      (N n) ((raw_restart_below_iff_least_top hR _).2 J)

#print axioms raw_restart_below_iff_least_top
#print axioms point_le_raw_carlson_top_iff_native_match
#print axioms native_match_iff_no_raw_restart_below_finite_cuts
end
end LogicUnity.CrossRepo.DotWilkenBridgeRawRestartCuts

