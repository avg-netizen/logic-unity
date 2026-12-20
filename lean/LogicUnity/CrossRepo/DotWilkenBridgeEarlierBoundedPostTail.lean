import LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
import LogicUnity.CrossRepo.DotWilkenBridgeSeededTailNormalize
import LogicUnity.CrossRepo.DotWilkenBridgeNativeRestartGrid
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCellFold
import LogicUnity.CrossRepo.DotWilkenBridgePureFanReflection

namespace LogicUnity.CrossRepo.DotWilkenBridgeEarlierBoundedPostTail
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

/-- Strictly interior residual seed can be pulled back below an ordinary
exact cycle-limit host, not just below the first restart. -/
theorem bounded_terminal_seed_reflects {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (aA : a<A) (E : IsEps a) (K : kappaVal R a=a)
    (Top : muVal R a=a^ω) (S : Room R a r) (rr : 1<r) :
    ∀ Y : Finset O, (∀ p∈Y,1<p ∧ p<r) →
      ∃ x u v s t : O, Tail4 R x u v s ∧ s≤t ∧ R 1 x t ∧ t<a ∧
        ∃ f : O→O, SeedMap R Y f ∧ ∀ p∈Y,s<f p ∧ f p≤t := by
  let ξ : O := (ω:O)^(a*ω)
  let v := nuVal R a ξ
  let y := v+a*(a*ω)
  let w := v+a*(a*ω+1)
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  have ap := b1.pos
  have M : ξ=muVal R a := (idx_power E).trans Top.symm
  have J : ξ≤muVal R a := M.le
  have Id : idx a=ξ := rfl
  have Rm : w+r≤lhVal a := by simpa only [Room,Id,offset,w,add_assoc] using S.2
  have r1 : 1<r := rr
  have vw : v≤w := le_self_add
  have vy : v<y := lt_add_of_pos_right _ (mul_pos ap (mul_pos ap omega0_pos))
  have eq : w=y+a := by simp [w,y,mul_add_one,add_assoc]
  have yw : y<w := eq.symm ▸ lt_add_of_pos_right _ ap
  have bnd : w+1<lhVal a := ((add_lt_add_iff_left w).2 r1).trans_le Rm
  have Bar {u : O} (V : v≤u) (U : u≤w+1) : u∈blockJBar R a ξ := by
    unfold blockJBar
    rw [if_neg M.not_lt]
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
  intro Y YB
  let h := max (Y.sup id) 1
  let t := w+h
  let f := fun p : O=>w+p
  have hr : h<r := max_lt ((Finset.sup_lt_iff r1.pos).2 fun p P=>(YB p P).2) r1
  have st : w+1≤t := (add_le_add_iff_left _).2 (le_max_right (Y.sup id) 1)
  have tL : t<lhVal a := ((add_lt_add_iff_left w).2 hr).trans_le Rm
  have Rvt : R 1 v t := bar_rowone hR b1 aA bi J
    (by rw [blockJBar,if_neg M.not_lt]; exact ⟨vw.trans le_self_add,tL.le⟩)
  have sF (p) (P : p∈Y) : w+1 < f p := (add_lt_add_iff_left w).2 (YB p P).1
  have tF (p) (P : p∈Y) : f p≤t := (add_le_add_iff_left w).2
    ((Finset.le_sup (f:=id) P).trans (le_max_left _ _))
  have RoomA := S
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
    · exact vy.trans (yw.trans ((lt_add_one _).trans bnd))
    · exact yw.trans ((lt_add_one _).trans bnd)
    · exact (lt_add_one _).trans bnd
    · exact bnd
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
      (zero_lt_one.trans (YB p P).1) T.le (((YB q Q).2.trans RoomA.1).le.trans_eq K.symm)).1.2 H
    unfold DotWilkenBridgeBlockFold.address at J'
    rw [K] at J'
    exact C.2.1 _ (fS p P) _ (fS q Q) J'
  · intro p P q Q T H
    have J' := (positive_residue_rows (α:=a) (q:=a*ω+1) hR aA E J
      (zero_lt_one.trans (YB p P).1) T.le (((YB q Q).2.trans RoomA.1).le.trans_eq K.symm)).2.2 H
    unfold DotWilkenBridgeBlockFold.address at J'
    rw [K] at J'
    exact C.2.2 _ (fS p P) _ (fS q Q) J'
  · intro p P
    have B : g (f p)≤g t := by
      rcases (tF p P).lt_or_eq with H|H
      · exact (C.1 _ (fS p P) _ tS H).le
      · rw [H]
    exact ⟨C.1 _ sS _ (fS p P) (sF p P),B⟩

#print axioms bounded_terminal_seed_reflects
end
end LogicUnity.CrossRepo.DotWilkenBridgeEarlierBoundedPostTail
