import LogicUnity.CrossRepo.DotWilkenBridgeWideRestartLandmarks
import LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
import LogicUnity.CrossRepo.DotWilkenBridgeSeededTailNormalize
import LogicUnity.CrossRepo.DotWilkenBridgeNativeRestartGrid
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCellFold
import LogicUnity.CrossRepo.DotWilkenBridgePureFanReflection

namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictCyclePayload
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon rel1)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnCarlson2016Part1Sec2 (div_rem_unique)
open DotWilkenBridgeSeededTailNormalize
open RnSerialCalibration (rows2_rows1)
open DotWilkenBridgeNativeCycleLimitRoom
open AnswerCoreFirstChainThreshold DotWilkenBridgeNativeCellFold DotWilkenBridgeLeastPureTail
noncomputable section
set_option maxHeartbeats 2100000

/-- An interior residual payload in the actual nonterminal limit-power bar
reflects below any strict cycle carrier, including the first three-chain index. -/
theorem strict_cycle_seed_reflects {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : IsEps a) (K : kappaVal R a=a)
    (Top : a^ω<muVal R a) :
    ∀ Y : Finset O, (∀ p∈Y,1<p ∧ p<a) →
      ∃ x u v s t : O, Tail4 R x u v s ∧ s≤t ∧ R 1 x t ∧ t<a ∧
        ∃ f : O→O, SeedMap R Y f ∧ ∀ p∈Y,s<f p ∧ f p≤t := by
  let ξ : O := (ω:O)^(a*ω)
  let v := nuVal R a ξ
  let y := v+a*(a*ω)
  let w := v+a*(a*ω+1)
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  have ap := b1.pos
  have M : ξ<muVal R a := (idx_power E).trans_lt Top
  have J := M.le
  have End : w+a=nuVal R a (ξ+1) := by
    have P := powerCap_image hR aA E M
    rw [powerCap_cycle_limit_exact hR aA E M,
      ←add_zero (a*(a*ω+2)), lift_mul_add ap, kappaVal_zero hR, add_zero, K] at P
    change v+a*(a*ω+2)=_ at P
    change v+a*(a*ω+1)+a=_
    rw [add_assoc,←mul_add_one,add_assoc,one_add_one_eq_two]
    exact P
  have EL : nuVal R a (ξ+1)≤lhVal a :=
    (nuVal_mem_nuSet hR b1 aA bi (add_one_le_of_lt M)).1.2
  have vw : v≤w := le_self_add
  have vy : v<y := lt_add_of_pos_right _ (mul_pos ap (mul_pos ap omega0_pos))
  have eq : w=y+a := by simp [w,y,mul_add_one,add_assoc]
  have yw : y<w := eq.symm ▸ lt_add_of_pos_right _ ap
  have bnd : w+1<nuVal R a (ξ+1) := ((add_lt_add_iff_left w).2 b1).trans_eq End
  have Bar {u : O} (V : v≤u) (U : u<nuVal R a (ξ+1)) : u∈blockJBar R a ξ := by
    rw [blockJBar,if_pos M]
    exact ⟨V,U⟩
  have r2 (j : O) (Q : v+a*j≤w+1) : R 2 v (v+a*j) := by
    apply (rowTwo_nuVal_iff_mem_bar_dvd hR b1 aA bi J).2
    exact ⟨Bar le_self_add (Q.trans_lt bnd),dvd_add (nuVal_mem_nuSet hR b1 aA bi J).2.1 (K.symm ▸ dvd_mul_right _ _)⟩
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
      exact Bar (vw.trans le_self_add) bnd
    have F := (chart_order_reduction_bar hR aA E J (mul_pos ap (mul_pos ap omega0_pos))
      B (in_bar_below_core hR aA E J B)).1.1 T'
    rwa [C0,C1] at F
  intro Y YB
  let h := max (Y.sup id) 1
  let t := w+h
  let f := fun p : O=>w+p
  have hr : h<a := max_lt ((Finset.sup_lt_iff b1.pos).2 fun p P=>(YB p P).2) b1
  have st : w+1≤t := (add_le_add_iff_left _).2 (le_max_right (Y.sup id) 1)
  have tN : t<nuVal R a (ξ+1) := ((add_lt_add_iff_left w).2 hr).trans_eq End
  have tL : t<lhVal a := tN.trans_le EL
  have Rvt : R 1 v t := bar_rowone hR b1 aA bi J
    (Bar (vw.trans le_self_add) tN)
  have sF (p) (P : p∈Y) : w+1 < f p := (add_lt_add_iff_left w).2 (YB p P).1
  have tF (p) (P : p∈Y) : f p≤t := (add_le_add_iff_left w).2
    ((Finset.le_sup (f:=id) P).trans (le_max_left _ _))
  let S := insert v (insert y (insert w (insert (w+1) (insert t (Y.image f)))))
  have vS : v∈S := by simp [S]
  have yS : y∈S := by simp [S]
  have wS : w∈S := by simp [S]
  have sS : w+1∈S := by simp [S]
  have tS : t∈S := by simp [S]
  have fS (p) (P : p∈Y) : f p∈S := by
    simp only [S,Finset.mem_insert,Finset.mem_image]
    exact .inr (.inr (.inr (.inr (.inr ⟨p,P,rfl⟩))))
  have Slt (p) (P : p∈S) : p<lhVal a := by
    simp only [S,Finset.mem_insert,Finset.mem_image] at P
    rcases P with rfl|rfl|rfl|rfl|rfl|⟨x,X,rfl⟩
    · exact vy.trans (yw.trans ((lt_add_one _).trans (bnd.trans_le EL)))
    · exact yw.trans ((lt_add_one _).trans (bnd.trans_le EL))
    · exact (lt_add_one _).trans (bnd.trans_le EL)
    · exact bnd.trans_le EL
    · exact tL
    · exact (tF x X).trans_lt tL
  have H1 := (kappaVal_spec hR aA).2.1.1
  change R 1 (kappaVal R a) (lhVal a) at H1
  rw [K] at H1
  obtain ⟨g,C,U,_⟩ := covering_lt_of_rowOne hR H1 Slt
  let g' := fun p : O=>g (f p)
  refine ⟨g v,g y,g w,g (w+1),g t,⟨C.1 _ vS _ yS vy,C.1 _ yS _ wS yw,
    C.1 _ wS _ sS (lt_add_one _),C.2.2 _ vS _ yS dy,C.2.2 _ vS _ wS dw,
    C.2.1 _ yS _ sS lead⟩,?_,C.2.1 _ vS _ tS Rvt,U _ tS,g',⟨?_,?_,?_⟩,?_⟩
  · rcases st.lt_or_eq with H|H
    · exact (C.1 _ sS _ tS H).le
    · rw [H]
  · intro p P q Q T
    exact C.1 _ (fS p P) _ (fS q Q) ((add_lt_add_iff_left _).2 T)
  · intro p P q Q T H
    have J' := (positive_residue_rows (α:=a) (q:=a*ω+1) hR aA E J
      (zero_lt_one.trans (YB p P).1) T.le ((YB q Q).2.le.trans_eq K.symm)).1.2 H
    unfold DotWilkenBridgeBlockFold.address at J'
    rw [K] at J'
    exact C.2.1 _ (fS p P) _ (fS q Q) J'
  · intro p P q Q T H
    have J' := (positive_residue_rows (α:=a) (q:=a*ω+1) hR aA E J
      (zero_lt_one.trans (YB p P).1) T.le ((YB q Q).2.le.trans_eq K.symm)).2.2 H
    unfold DotWilkenBridgeBlockFold.address at J'
    rw [K] at J'
    exact C.2.2 _ (fS p P) _ (fS q Q) J'
  · intro p P
    have B : g (f p)≤g t := by
      rcases (tF p P).lt_or_eq with H|H
      · exact (C.1 _ (fS p P) _ tS H).le
      · rw [H]
    exact ⟨C.1 _ sS _ (fS p P) (sF p P),B⟩

#print axioms strict_cycle_seed_reflects
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictCyclePayload
