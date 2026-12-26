-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightClosedBoundary; 132 of 148 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightOrderReductionBar
import LogicUnity.CrossRepo.DotWilkenHeightRelativeLaws

/-! # DotWilkenHeightClosedBoundary

3 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`strict_relative_row2_target_grid_cofinal`, `no_proper_rel2_into_succ_multiple`,
`nonterminal_closed_boundary`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel2 rel1_le rel2_spec Cover Cof admissible_epsilon native_kappa_gt_one on_grid)

open RnCarlsonRow2Recurrence RnKappaRecursion

open RnCarlson2016Part1Sec2

open RnKappaIndex (laws)

theorem strict_relative_row2_target_grid_cofinal {ρ a b : O} (rp : 0<ρ)
    (ab : a<b) (r : rel2 ρ a b) :
    ∀ u<b,∃ d, u<d ∧ d<b ∧ ρ∣d := by
  let X : Finset O := ∅
  let Y : Finset O := {0}
  have r₁ := DotAnswerCoreWall.rel2_le_rel1 r
  have pa := strict_rel1_pos rp ab r₁
  have cX : IsRhoClosed ρ (↑X:Set O) := by
    intro x hx
    exact False.elim (Finset.notMem_empty _ hx)
  have cY : IsRhoClosed ρ (↑Y:Set O) := by
    apply (lemma_2_2_3_f0 rp).2
    intro y hy
    have e : y=0 := Finset.mem_singleton.mp hy
    subst y
    rwa [(fOp_zero_eq_self_iff_dvd rp).2 (dvd_zero _)]
  have cof : Cof ρ (rel1 ρ) (rel2 ρ) X Y a := by
    intro u ua
    obtain ⟨z,uz,za,zd⟩ := rel_strict_mult_cofinal rp ab r₁ u ua
    let f : O→O := fun _=>z
    have EY : X∪Y=Y := Finset.empty_union _
    refine ⟨f, ⟨⟨?_,⟨?_,?_⟩,?_⟩,by simp [X]⟩,?_⟩
    · rwa [EY]
    · rw [EY]
      intro x hx y hy h
      exact False.elim (h.ne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))
    · rw [EY]
      intro x hx y hy i hi
      have ex : x=0 := Finset.mem_singleton.mp hx
      have ey : y=0 := Finset.mem_singleton.mp hy
      subst x; subst y
      change fOp ρ i 0 = 0 ↔ fOp ρ i z=z
      have rz := (rem_eq_zero_iff_dvd rp).2 zd
      have fz : fOp ρ i z=z+i := by simp [fOp,rz]
      have f0 : fOp ρ i 0=i := by simp [fOp,RnCarlson2016Part1Sec2.rem]
      rw [f0,fz]
      exact ⟨fun h=>by rw [h,add_zero],fun h=>add_left_cancel (h.trans (add_zero z).symm)⟩
    · rw [EY]
      intro x hx y hy
      exact ⟨fun _=>DotAnswerCoreWall.rel1_refl _ _,fun _=>rel2_refl _ _⟩
    · exact fun y hy=>⟨uz,za⟩
  intro u ub
  obtain ⟨f,G,bds⟩ := (rel2_spec.1 r).2.1 X Y (by simp [X])
    (by simpa [Y] using pa) cX cY (by simp [X]) cof u ub
  have h0 : (0:O)∈X∪Y := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have rm := (cover_pin_rem rp G h0).2
  rw [Ordinal.zero_mod] at rm
  change RnCarlson2016Part1Sec2.rem ρ (f 0)=0 at rm
  exact ⟨f 0,(bds 0 (Finset.mem_singleton_self _)).1,(bds 0 (Finset.mem_singleton_self _)).2,
    (rem_eq_zero_iff_dvd rp).1 rm⟩

theorem no_proper_rel2_into_succ_multiple {ρ a q : O} (rp : 0<ρ) (aq : a<ρ*(q+1)) :
    ¬rel2 ρ a (ρ*(q+1)) := by
  intro r
  have s : ρ*q<ρ*(q+1) := (mul_lt_mul_iff_right₀ rp).2 (lt_add_one q)
  obtain ⟨d,qd,db,j,rfl⟩ := strict_relative_row2_target_grid_cofinal rp aq r _ s
  exact ((mul_lt_mul_iff_right₀ rp).1 qd).not_ge
    (Order.le_of_lt_succ ((mul_lt_mul_iff_right₀ rp).1 db))

theorem nonterminal_closed_boundary {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ<muVal rows α)
    (pa : 0<a) (al : liftChart rows α (nuVal rows α ξ) a<nuVal rows α (ξ+1)) :
    ∃ b, liftChart rows α (nuVal rows α ξ) b=nuVal rows α (ξ+1) ∧
      (rel1 α a b ↔ rows 1 (liftChart rows α (nuVal rows α ξ) a) (nuVal rows α (ξ+1))) ∧
      (rel2 α a b ↔ rows 2 (liftChart rows α (nuVal rows α ξ) a) (nuVal rows α (ξ+1))) := by
  classical
  let v := nuVal rows α ξ
  let L := lh2 rows v
  let k := kappaVal rows α
  let lift := liftChart rows α v
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have m := chart_strictMono (v:=v) hR aa ep
  have hL := nuVal_le_lh2_le_lhVal hR a1 aa ai ξμ.le
  have vd := (nuVal_mem_nuSet hR a1 aa ai ξμ.le).2.1
  obtain ⟨q,e⟩ := on_grid kp vd hL.2.2 hL.1
  let b := α*(q+1)
  have bz : lift b=nuVal rows α (ξ+1) := by
    rw [nuVal_succ_eq_lh2_add_kappa hR a1 aa ai ξμ]
    change lift b=L+k
    have eL : L=v+k*q := e
    rw [eL,add_assoc,←mul_add_one]
    change liftChart rows α v (α*(q+1))=_
    rw [←add_zero (α*(q+1)),lift_mul_add ap,kappaVal_zero hR,add_zero]
  have ab : a<b := m.lt_iff_lt.mp (al.trans_eq bz.symm)
  refine ⟨b,bz,?_,?_⟩
  · have aLim : Order.IsSuccLimit α := by
      rw [←ep]
      exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 ap.ne'
    have bLim : Order.IsSuccLimit b := Ordinal.isSuccLimit_mul_left aLim (zero_le.trans_lt (lt_add_one q))
    have cut (z : O) (hz : z<b) : lift z∈blockJBar rows α ξ := by
      unfold blockJBar
      rw [if_pos ξμ]
      exact ⟨chart_base_le rows α v z,(m hz).trans_eq bz⟩
    have cTop : nuVal rows α (ξ+1)<Alexander313.Carlson.coreBound :=
      (nuVal_mem_nuSet hR a1 aa ai (Order.add_one_le_of_lt ξμ)).1.2.trans_lt
        (lhVal_lt_coreBound aa)
    have agree (z : O) (hz : z<b) := (chart_order_reduction_bar hR aa ep ξμ.le pa
      (cut z hz) ((m hz).trans (bz.trans_lt cTop))).1
    constructor
    · intro r
      let Z := Set.Ico a b
      letI : Nonempty Z := ⟨⟨a,le_rfl,ab⟩⟩
      have iS : (⨆ z : Z,z.val)=b := by
        apply le_antisymm (Ordinal.iSup_le fun z : Z=>z.2.2.le)
        apply le_of_forall_lt
        intro x xb
        let y := max a (x+1)
        have yb : y<b := max_lt ab (bLim.add_one_lt xb)
        exact (lt_add_one x).trans_le ((le_max_right _ _).trans
          (Ordinal.le_iSup (fun z:Z=>z.1) ⟨y,le_max_left _ _,yb⟩))
      let t := ⨆ z:Z,lift z.1
      have von : v≤t := (chart_base_le rows α v a).trans
        (Ordinal.le_iSup (fun z:Z=>lift z.1) ⟨a,le_rfl,ab⟩)
      have lS : lift b=t := by
        apply le_antisymm _ (Ordinal.iSup_le fun z:Z=>(m z.2.2).le)
        apply (chart_adjunction hR aa ep von).2
        rw [←iS]
        exact Ordinal.iSup_le fun z:Z=>(chart_adjunction hR aa ep von).1
          (Ordinal.le_iSup (fun z:Z=>lift z.1) z)
      let S := Set.range (fun z:Z=>lift z.1)
      have ss : sSup S = lift b := sSup_range.trans lS.symm
      have h := RnCarlson2016BasicLemmas.lemma_3_8_2 hR (S:=S)
        (Set.range_nonempty _) ⟨lift b,by rintro _ ⟨z,rfl⟩; exact (m z.2.2).le⟩ (by
          rintro _ ⟨z,rfl⟩
          exact (agree z.1 z.2.2).1 (relative_first_between z.2.1 z.2.2.le r))
      rwa [ss,bz] at h
    · intro r
      exact relative_first_limit bLim ab (fun z az zb=>(agree z zb).2
        ((laws hR).between r (m.monotone az) ((m zb).trans_eq bz).le))
  · refine iff_of_false (no_proper_rel2_into_succ_multiple ap ab) ?_
    exact fun r => (nuVal_mem_nuSet hR a1 aa ai (Order.add_one_le_of_lt ξμ)).2.2
      _ al r

end LogicUnity.CrossRepo.DotWilkenHeight
