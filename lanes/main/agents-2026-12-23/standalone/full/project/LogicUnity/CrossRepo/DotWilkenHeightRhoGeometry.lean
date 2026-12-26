-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightRhoGeometry; 89 of 107 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotAnswerCoreWallFirst

/-! # DotWilkenHeightRhoGeometry

5 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`rel2_refl`, `strict_rel1_pos`, `rel_strict_mult_cofinal`, `rel_divisibles_le_floor`,
`strict_rel2_target_dvd`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_spec rel2_spec rel1_refl rel2_le_rel1 rel1_le rel2_le proper_rel1_dvd finite_base_no_proper_rel1 Cover Cof)

open RnCarlson2016Part1Sec2 (IsRhoClosed IsRhoEmb IsRhoCovering fOp fOp_zero fOp_zero_le fOp_zero_eq_self_iff_dvd lemma_2_2_3_f0 lemma_2_4_1_imp_2 lemma_2_4_2_imp_3 lemma_2_4_3_imp_1)

theorem rel2_refl (ρ z : O) : rel2 ρ z z := by
  refine rel2_spec.mpr ⟨le_rfl,fun _ _ _ _ _ _ _ h=>h,?_⟩
  intro X Y hx hy cl
  have nil : Y=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun y hm=>(hy y hm).2.not_ge (hy y hm).1
  subst Y
  refine ⟨id,⟨⟨cl,?_⟩,fun _ _=>rfl⟩,by simp,by simp,by simp⟩
  exact ⟨⟨fun _ _ _ _ e=>e,fun _ _ _ _ _ _=>Iff.rfl⟩,fun _ _ _ _=>⟨id,id⟩⟩

theorem strict_rel1_pos {ρ x y : O} (rp : 0<ρ) (xy : x<y) (h : rel1 ρ x y) : 0<x := by
  rcases eq_zero_or_pos x with rfl|p
  · exact (finite_base_no_proper_rel1 rp 0 (by simpa using xy) (by simpa using h)).elim
  · exact p

theorem rel_strict_mult_cofinal {ρ x y : O} (rp : 0<ρ) (xy : x<y) (h : rel1 ρ x y) :
    ∀ u<x, ∃ z, u<z ∧ z<x ∧ ρ∣z := by
  classical
  have xd := proper_rel1_dvd rp xy h
  intro u ux
  let X : Finset O := {u,fOp ρ 0 u}
  let Y : Finset O := {x}
  have Xl : ∀ t∈X,t<x := by
    intro t ht
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact ux
    · exact (fOp_zero_le ρ u).trans_lt ux
  have cl : IsRhoClosed ρ (↑(X∪Y) : Set O) := by
    apply (lemma_2_2_3_f0 rp).mpr
    intro z hz
    have e : z=u ∨ z=fOp ρ 0 u ∨ z=x := by simpa [X,Y,or_assoc] using hz
    rcases e with rfl|rfl|rfl
    · simp [X,Y]
    · have d : ρ∣fOp ρ 0 u := ⟨u/ρ,fOp_zero ρ u⟩
      simp [X,Y,(fOp_zero_eq_self_iff_dvd rp).mpr d]
    · simp [X,Y,(fOp_zero_eq_self_iff_dvd rp).mpr xd]
  obtain ⟨f,F,gap,lt,_⟩ := (rel1_spec.mp h).2 X Y Xl (by simpa [Y] using xy) cl
  have em := (lemma_2_4_1_imp_2 rp cl F.1.2.1) x 0 xd rp (by simp [Y])
  exact ⟨f x,gap u (by simp [X]) x (by simp [Y]),lt x (by simp [Y]),em.2⟩

theorem rel_divisibles_le_floor {ρ b z : O} (rp : 0<ρ) (zd : ρ∣z) (l : z<b) :
    z≤fOp ρ 0 b := by
  rw [fOp_zero]
  obtain ⟨q,rfl⟩ := zd
  apply mul_le_mul_right _ ρ
  by_contra! e
  have e2 : ρ*(b/ρ+1)≤ρ*q := mul_le_mul_right (Order.add_one_le_of_lt e) ρ
  have b2 : b<ρ*(b/ρ+1) := by
    have p := (add_lt_add_iff_left (ρ*(b/ρ))).mpr (Ordinal.mod_lt b rp.ne')
    exact ((Ordinal.div_add_mod b ρ).symm.trans_lt p).trans_eq (mul_add_one _ _).symm
  exact l.not_ge (b2.le.trans e2)

theorem strict_rel2_target_dvd {ρ a b : O} (rp : 0<ρ) (ab : a<b) (h : rel2 ρ a b) :
    ρ∣b := by
  classical
  have pa := strict_rel1_pos rp ab (rel2_le_rel1 h)
  let X : Finset O := ∅
  let Y : Finset O := {0}
  have clX : IsRhoClosed ρ (↑X : Set O) := by
    apply (lemma_2_2_3_f0 rp).mpr; simp [X]
  have clY : IsRhoClosed ρ (↑Y : Set O) := by
    apply (lemma_2_2_3_f0 rp).mpr
    have e : fOp ρ 0 0=0 := (fOp_zero_eq_self_iff_dvd rp).mpr (dvd_zero _)
    simp [Y,e]
  have clXY : IsRhoClosed ρ (↑(X∪Y) : Set O) := by simpa [X] using clY
  have cf : Cof ρ (rel1 ρ) (rel2 ρ) X Y a := by
    intro u ua
    obtain ⟨z,uz,za,zd⟩ := rel_strict_mult_cofinal rp ab (rel2_le_rel1 h) u ua
    refine ⟨fun _=>z,⟨⟨clXY,?_⟩,by simp [X]⟩,by simpa [Y] using And.intro uz za⟩
    constructor
    · have M : StrictMonoOn (fun _ : O=>z) (↑(X∪Y) : Set O) := by
        intro s hs t ht st
        have zs : s=0 := by simpa [X,Y] using hs
        have zt : t=0 := by simpa [X,Y] using ht
        exact (st.ne (zs.trans zt.symm)).elim
      apply lemma_2_4_3_imp_1 rp clXY M
      apply lemma_2_4_2_imp_3 rp clXY
      intro s r sd rρ sr
      have ez : s+r=0 := by simpa [X,Y] using sr
      have rz : r=0 := le_antisymm (le_add_self.trans_eq ez) zero_le
      simp [rz,zd]
    · intro s hs t ht
      exact ⟨fun _=>rel1_refl ρ z,fun _=>rel2_refl ρ z⟩
  have bcf : Cof ρ (rel1 ρ) (rel2 ρ) X Y b :=
    (rel2_spec.mp h).2.1 X Y (by simp [X]) (by simpa [Y] using pa) clX clY (by simp [X]) cf
  by_contra bnd
  have bl : fOp ρ 0 b<b :=
    lt_of_le_of_ne (fOp_zero_le ρ b) (fun e=>bnd ((fOp_zero_eq_self_iff_dvd rp).mp e))
  obtain ⟨g,G,hit⟩ := bcf _ bl
  have gd := ((lemma_2_4_1_imp_2 rp clXY G.1.2.1) 0 0 (dvd_zero _) rp (by simp [X,Y])).2
  obtain ⟨z1,z2⟩ := hit 0 (by simp [Y])
  exact z1.not_ge (rel_divisibles_le_floor rp gd z2)

end LogicUnity.CrossRepo.DotWilkenHeight
