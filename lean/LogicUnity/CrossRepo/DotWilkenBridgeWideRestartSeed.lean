import LogicUnity.CrossRepo.DotWilkenBridgeWideOrdinarySeeds

namespace LogicUnity.CrossRepo.DotWilkenBridgeWideRestartSeed
open Ordinal Order OriginalProblems.Patterns Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion
open RnDepthTwo (Ex)
open RnSerialCalibration (rows2_rows1)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeNativeSecondTower (G G_normal nextCheck_fixed)
open DotWilkenBridgeNativeRestartGrid (first_native_restart_wall_closed_form)
open DotWilkenBridgeTransfiniteOrdinaryAdvance (first_strict_native_restart_eq_arithmetic)
open DotWilkenBridgeStackedRoofSyntax (Head Transports)
open DotWilkenBridgeVariableRoofGeometry (WeakBare weak_bare_lt)
open DotWilkenBridgeWideHeadCells DotWilkenBridgeWideSeedFamily DotWilkenBridgeWideOrdinarySeeds
open AnswerCoreFirstChainThreshold
open Wilken2021 (one_lt_of_eps)
noncomputable section
set_option maxHeartbeats 2600000

def RestartPentagon (R : Rows) (x e : O) : Prop :=
  ∃ u v y,BeyondCyclePat R x u v y e ∧ R 1 x e

theorem pentagon_weak_bare {R : Rows} {x e : O} (H : RestartPentagon R x e) :
    WeakBare R x e := by
  obtain ⟨u,v,y,⟨X,U,V,Y,R1,R2,R3,R4⟩,RE⟩ := H
  exact ⟨u,v,y,⟨X,U,V,R1,R2,R4⟩,Y.le,RE⟩

theorem restart_pentagon_moves : Transports RestartPentagon := by
  rintro R x e f ⟨u,v,y,⟨X,U,V,Y,R1,R2,R3,R4⟩,RE⟩ F Row
  have Ux := X.le
  have Vx := X.le.trans U.le
  have Yx := Vx.trans V.le
  have VE := V.le.trans Y.le
  have UE := U.le.trans VE
  have XE := X.le.trans UE
  exact ⟨f u,f v,f y,
    ⟨F x u le_rfl X UE,F u v Ux U VE,F v y Vx V Y.le,F y e Yx Y le_rfl,
      (Row x u le_rfl X.le UE).2 R1,(Row x v le_rfl Vx VE).2 R2,
      (Row x e le_rfl XE le_rfl).2 R3,(Row u y Ux (U.trans V).le Y.le).1 R4⟩,
    (Row x e le_rfl XE le_rfl).1 RE⟩

private def pentagonMatrix : Matrix :=
  .conj (.neg (.le 0 4))
  (.conj (.neg (.le 1 0))
  (.conj (.neg (.le 2 1))
  (.conj (.neg (.le 3 2))
  (.conj (.row 2 4 0)
  (.conj (.row 2 4 1)
  (.conj (.row 2 4 3)
  (.conj (.row 1 0 2) (.row 1 4 3))))))))

theorem restart_pentagon_ex (R : Rows) : Ex R (RestartPentagon R) := by
  refine ⟨3,pentagonMatrix,by simp [pentagonMatrix,Matrix.inScope],?_⟩
  intro x e
  constructor
  · rintro ⟨u,v,y,⟨X,U,V,Y,R1,R2,R3,R4⟩,RE⟩
    let f (i : Nat) : O := if i=0 then u else if i=1 then v else if i=2 then y else if i=3 then e else x
    refine ⟨f,?_,by simp [f],by simp [f],?_⟩
    · intro i I
      interval_cases i <;> simp [f]
      · exact (U.trans (V.trans Y)).le
      · exact (V.trans Y).le
      · exact Y.le
    · simpa [pentagonMatrix,Matrix.eval,f,not_le] using ⟨X,U,V,Y,R1,R2,R3,R4,RE⟩
  · rintro ⟨f,_,E,X,H⟩
    have Q : x<f 0 ∧ f 0<f 1 ∧ f 1<f 2 ∧ f 2<e ∧
        R 2 x (f 0) ∧ R 2 x (f 1) ∧ R 2 x e ∧ R 1 (f 0) (f 2) ∧ R 1 x e := by
      simpa only [pentagonMatrix,Matrix.eval,E,X,not_le,show (2:Nat)≤2 by decide,
        show (1:Nat)≤2 by decide,true_and] using H
    obtain ⟨A,B,C,D,R1,R2,R3,R4,RE⟩ := Q
    exact ⟨f 0,f 1,f 2,⟨A,B,C,D,R1,R2,R3,R4⟩,RE⟩

theorem actual_restart_pentagon {R : Rows} (hR : presents (·≤2) false R) :
    point<lhVal point ∧ Head RestartPentagon R 0 (lhVal point) ∧
      ∀ u e,Head RestartPentagon R u e→point<e := by
  have J := first_strict_native_restart_eq_arithmetic hR
  have W := (firstChartBeyondCycle_muVal_eq hR).2.1
  have V := first_native_restart_wall_closed_form hR
  rw [J] at W
  dsimp only at V
  rw [J] at V
  have p1 := one_lt_of_eps point_eps
  have P : point≤point^ω := by
    simpa only [opow_one] using ((isNormal_opow p1).monotone one_lt_omega0.le)
  have qP : 0<point*(point*ω+2) :=
    mul_pos p1.pos (zero_lt_two.trans_le le_add_self)
  have L : point<lhVal point := (P.trans (Ordinal.le_mul_left _ omega0_pos)).trans_lt
    ((lt_add_of_pos_right _ qP).trans_eq V.symm)
  obtain ⟨x,u,v,y,e,T,E⟩ := exists_beyondCycle_of_value hR
  have XE : e=lhVal point := E.trans W.symm
  have R2 := T.2.2.2.2.2.2.1
  have xp : 0<x := by
    by_contra! h0
    have Z := nonpos_iff_eq_zero.1 h0
    have RE : R 1 0 e := Z ▸ rows2_rows1 hR R2
    have A : (0:O)<DotAnswerCoreWall.A := (one_lt_of_eps point_eps).pos.trans
      (((first_strict_native_restart_eq_arithmetic hR).symm.trans_lt
        (firstChartBeyondCycle_spec hR).1.1))
    have R0 : R 1 (kappaVal R 0) e := by rwa [kappaVal_zero hR]
    have E0 := (kappaVal_spec hR A).2.1.2 R0
    rw [lhVal_zero,XE] at E0
    exact (L.trans_le E0).not_ge p1.pos.le
  exact ⟨L,⟨x,xp,u,v,y,XE ▸ T,XE ▸ rows2_rows1 hR R2⟩,
    fun u e ⟨x,U,y,z,s,T,R1⟩=>L.trans_le (W.trans_le (beyondCycleValue_le_of_pat hR T))⟩

theorem physical_seed_at_first_restart_below_three_chain {R : Rows}
    (hR : presents (·≤2) false R) : Nonempty (WideSeed R point) := by
  obtain ⟨_,Occ,Min⟩ := actual_restart_pentagon hR
  have PH : point<nativeChainIndex 1 := (first_strict_native_restart_eq_arithmetic hR).symm.trans_lt
    (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have HC := wide_head_cell_of_earliest_occurrence hR (t:=point) le_rfl point_eps
    restart_pentagon_moves (fun _ _=>pentagon_weak_bare) (fun u e _=>Min u e)
  let F (j : point.ToType) := G (Ordinal.ToType.mk.symm j).1
  have FL (j : point.ToType) : F j < point :=
    (G_normal.strictMono (Ordinal.ToType.mk.symm j).2).trans_eq nextCheck_fixed
  have Cof (b : O) (B : b<point) : ∃ j,b < F j := by
    have L := NativeMuFirstLevel.eps_limit point_eps (one_lt_of_eps point_eps).pos
    have Fix : G point=point := nextCheck_fixed
    have Q := B.trans_eq Fix.symm
    rw [G_normal.apply_of_isSuccLimit L] at Q
    obtain ⟨j,J⟩ := Ordinal.lt_iSup_iff.mp Q
    exact ⟨Ordinal.ToType.mk j,by simpa only [F,Ordinal.ToType.mk.symm_apply_apply] using J⟩
  let S (j : point.ToType) : WideSeed R (F j) := Classical.choice
    (wide_seed_at_every_pre_restart_ordinary_position hR _ (Ordinal.ToType.mk.symm j).2)
  exact wide_seed_from_arbitrary_family hR PH point_eps HC restart_pentagon_ex
    (fun _ _ _ H=>weak_bare_lt (pentagon_weak_bare H)) restart_pentagon_moves FL Cof S
    ⟨_,le_rfl,Occ⟩

#print axioms restart_pentagon_moves
#print axioms restart_pentagon_ex
#print axioms actual_restart_pentagon
#print axioms physical_seed_at_first_restart_below_three_chain
end
end LogicUnity.CrossRepo.DotWilkenBridgeWideRestartSeed
