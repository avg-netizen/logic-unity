import LogicUnity.CrossRepo.DotWilkenBridgeNativeRestartGrid
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCellFold
import LogicUnity.CrossRepo.DotWilkenBridgePureFanReflection

namespace LogicUnity.CrossRepo.DotWilkenBridgeRestartCofinalPayload
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon rel1)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnCarlson2016Part1Sec2 (div_rem_unique)
open AnswerCoreFirstChainThreshold DotWilkenBridgeNativeCellFold DotWilkenBridgeLeastPureTail
noncomputable section
set_option maxHeartbeats 2100000

/-- The first native restart reflects a copy of every positively
bounded finite seed together with the surrounding four-point tail.
The seed lies above the tail's first row-one target. -/
theorem first_restart_reflects_seeded_tail {R : Rows} (hR : presents (·≤2) false R) :
    let a := FirstChartBeyondCycle R
    ∀ Y : Finset O, (∀ p∈Y,0<p ∧ p<a) →
      ∃ x u v t : O, Tail4 R x u v t ∧ t<a ∧
        ∃ f : O→O,
          (∀ p∈Y,u<f p ∧ f p<v) ∧
          (∀ p∈Y,∀ q∈Y,p<q → f p<f q) ∧
          (∀ p∈Y,∀ q∈Y,p<q → R 1 p q → R 1 (f p) (f q)) ∧
          (∀ p∈Y,∀ q∈Y,p<q → R 2 p q → R 2 (f p) (f q)) := by

  let a := FirstChartBeyondCycle R
  let ξ : O := (ω:O)^(a*ω+1)
  let v := nuVal R a ξ
  let y := v+a*(a*ω)
  let w := v+a*(a*ω+1)
  obtain ⟨aA,E,_⟩ := (firstChartBeyondCycle_spec hR).1
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  have ap := b1.pos
  have K : kappaVal R a=a := (firstChartBeyondCycle_is_native_wall hR).1
  obtain ⟨M,_,L⟩ := firstChartBeyondCycle_muVal_eq hR
  have J : ξ≤muVal R a := M.ge
  have H : lhVal a=v+a*(a*ω+2) := L
  have vw : v≤w := le_self_add
  have vy : v<y := lt_add_of_pos_right _ (mul_pos ap (mul_pos ap omega0_pos))
  have eq : w=y+a := by simp [w,y,mul_add_one,add_assoc]
  have yw : y<w := eq.symm ▸ lt_add_of_pos_right _ ap
  have bnd : w+1<lhVal a := by
    change v+a*(a*ω+1)+1<lhVal a
    rw [H,show a*ω+2=(a*ω+1)+1 by rw [add_assoc,one_add_one_eq_two],
      mul_add_one a (a*ω+1),←add_assoc]
    exact (add_lt_add_iff_left _).2 b1
  have Bar {u : O} (V : v≤u) (U : u≤w+1) : u∈blockJBar R a ξ := by
    unfold blockJBar
    rw [if_neg M.symm.not_lt]
    exact ⟨V,U.trans bnd.le⟩
  have r2 (j : O) (Q : v+a*j≤w+1) : R 2 v (v+a*j) := by
    apply (rowTwo_nuVal_iff_mem_bar_dvd hR b1 aA bi J).2
    exact ⟨Bar le_self_add Q,dvd_add (nuVal_mem_nuSet hR b1 aA bi J).2.1 (K.symm ▸ dvd_mul_right _ _)⟩
  have dy : R 2 v y := r2 (a*ω) (yw.trans (lt_add_one w)).le
  have dw : R 2 v w := r2 (a*ω+1) le_self_add
  have lead : R 1 y (w+1) := by
    obtain ⟨_,T,_⟩ := relative_first_cycle_limit_exact_lh (α:=a) E
    rw [relative_first_cycle_limit_ordinal E] at T
    have T' : rel1 a (a*(a*ω)) (a*(a*ω+1)+1) := by
      have F := T.1
      change rel1 a (a*(a*ω)) (a*(a*ω)+a+1) at F
      simpa only [mul_add_one] using F
    have C0 : liftChart R a v (a*(a*ω))=y := by
      rw [←add_zero (a*(a*ω)),lift_mul_add ap,kappaVal_zero hR,add_zero,K]
    have C1 : liftChart R a v (a*(a*ω+1)+1)=w+1 := by
      rw [lift_mul_add b1,K]
      have oneA : (0:O)+1<A := by simpa using b1.trans aA
      have K1 : kappaVal R 1=1 := by simpa only [zero_add,lhVal_zero] using kappaVal_succ hR oneA
      rw [K1]
    have B : liftChart R a v (a*(a*ω+1)+1)∈blockJBar R a ξ := by
      rw [C1]
      exact Bar (vw.trans le_self_add) le_rfl
    have F := (chart_order_reduction_bar hR aA E J (mul_pos ap (mul_pos ap omega0_pos))
      B (in_bar_below_core hR aA E J B)).1.1 T'
    rwa [C0,C1] at F
  dsimp only
  intro Y YB
  let t := fun p : O=>y+p
  let S := insert v (insert y (insert w (insert (w+1) (Y.image t))))
  have vS : v∈S := by simp [S]
  have yS : y∈S := by simp [S]
  have wS : w∈S := by simp [S]
  have ttop : w+1∈S := by simp [S]
  have tS (p) (P : p∈Y) : t p∈S := by
    simp only [S,Finset.mem_insert,Finset.mem_image]
    exact .inr (.inr (.inr (.inr ⟨p,P,rfl⟩)))
  have Ty (p) (P : p∈Y) : y<t p := lt_add_of_pos_right _ (YB p P).1
  have Tw (p) (P : p∈Y) : t p<w :=
    ((add_lt_add_iff_left y).2 (YB p P).2).trans_eq eq.symm
  have Slt (p) (P : p∈S) : p<lhVal a := by
    simp only [S,Finset.mem_insert,Finset.mem_image] at P
    rcases P with rfl|rfl|rfl|rfl|⟨x,X,rfl⟩
    · exact vy.trans (yw.trans ((lt_add_one _).trans bnd))
    · exact yw.trans ((lt_add_one _).trans bnd)
    · exact (lt_add_one _).trans bnd
    · exact bnd
    · exact (Tw x X).trans ((lt_add_one _).trans bnd)
  have H1 := (kappaVal_spec hR aA).2.1.1
  change R 1 (kappaVal R a) (lhVal a) at H1
  rw [K] at H1
  obtain ⟨g,C,U,_⟩ := covering_lt_of_rowOne hR H1 Slt
  let f := fun p : O=>g (t p)
  refine ⟨g v,g y,g w,g (w+1),⟨C.1 _ vS _ yS vy,C.1 _ yS _ wS yw,
    C.1 _ wS _ ttop (lt_add_one _),C.2.2 _ vS _ yS dy,C.2.2 _ vS _ wS dw,
    C.2.1 _ yS _ ttop lead⟩,U _ ttop,f,?_,?_,?_,?_⟩
  · intro p P
    exact ⟨C.1 _ yS _ (tS p P) (Ty p P),C.1 _ (tS p P) _ wS (Tw p P)⟩
  · intro p P q Q T
    exact C.1 _ (tS p P) _ (tS q Q) ((add_lt_add_iff_left _).2 T)
  · intro p P q Q T H
    have J' := (positive_residue_rows (α:=a) (q:=a*ω) hR aA E J (YB p P).1 T.le ((YB q Q).2.le.trans_eq K.symm)).1.2 H
    unfold DotWilkenBridgeBlockFold.address at J'
    rw [K] at J'
    exact C.2.1 _ (tS p P) _ (tS q Q) J'
  · intro p P q Q T H
    have J' := (positive_residue_rows (α:=a) (q:=a*ω) hR aA E J (YB p P).1 T.le ((YB q Q).2.le.trans_eq K.symm)).2.2 H
    unfold DotWilkenBridgeBlockFold.address at J'
    rw [K] at J'
    exact C.2.2 _ (tS p P) _ (tS q Q) J'

#print axioms first_restart_reflects_seeded_tail
end
end LogicUnity.CrossRepo.DotWilkenBridgeRestartCofinalPayload

