-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightRelativeGridRestart; 173 of 196 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotAnswerCoreWallFirst
import LogicUnity.CrossRepo.RnKappaIndex

/-! # DotWilkenHeightRelativeGridRestart

8 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`relative_fOp_shift_grid`, `relative_fOp_below_grid`, `relative_grid_tail_closed_iff`,
`relative_split_tail_closed`, `relative_grid_wall_pad_cover`, `RelativeTailAgreement`,
`relative_tail_conjugate_cover`, `relative_tail_project_cover`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le rel2_le_rel1)

open RnCarlson2016Part1Sec2

open RnKappaIndex (Wall)

theorem relative_fOp_shift_grid {ρ d : O} (p : 0 < ρ) (dvd : ρ ∣ d) (i x : O) :
    fOp ρ i (d+x)=d+fOp ρ i x := by
  obtain ⟨q,rfl⟩ := dvd
  let r := x%ρ
  let j := x/ρ
  have D : ρ*j+r=x := Ordinal.div_add_mod x ρ
  have rm : r<ρ := Ordinal.mod_lt x p.ne'
  conv_lhs => rw [←D,←add_assoc,←mul_add,fOp_of_mul_add rm]
  conv_rhs => rw [←D,fOp_of_mul_add rm]
  split_ifs <;> simp only [mul_add,add_assoc]

theorem relative_fOp_below_grid {ρ d i x : O} (p : 0 < ρ)
    (dvd : ρ∣d) (ih : i<ρ) (xd : x<d) : fOp ρ i x<d := by
  obtain ⟨q,rfl⟩ := dvd
  have J := (Ordinal.lt_mul_iff_div_lt p.ne').1 xd
  let r := x%ρ
  let j := x/ρ
  have D : ρ*j+r=x := Ordinal.div_add_mod x ρ
  have rm : r<ρ := Ordinal.mod_lt x p.ne'
  rw [←D,fOp_of_mul_add rm]
  have H : ρ*j+ρ≤ρ*q := by
    rw [←mul_add_one]
    exact mul_le_mul_right (Order.add_one_le_of_lt J) _
  split_ifs
  · exact ((add_lt_add_iff_left _).2 ih).trans_le H
  · exact (lt_add_of_pos_right _ p).trans_le H

theorem relative_grid_tail_closed_iff {ρ d : O} (p : 0 < ρ) (D : ρ∣d)
    (X : Set O) : IsRhoClosed ρ ((fun x=>d+x) '' X) ↔ IsRhoClosed ρ X := by
  simp only [lemma_2_2_3_f0 p]
  constructor
  · intro H x m
    obtain ⟨z,zm,E⟩ := H (d+x) ⟨x,m,rfl⟩
    rw [relative_fOp_shift_grid p D,add_right_inj] at E
    exact E ▸ zm
  · intro H y hy
    obtain ⟨x,m,E⟩ := hy
    rw [←E,relative_fOp_shift_grid p D]
    exact ⟨fOp ρ 0 x,H x m,rfl⟩

theorem relative_split_tail_closed {ρ d : O} (p : 0 < ρ) (D : ρ∣d)
    {X : Set O} (C : IsRhoClosed ρ X) :
    IsRhoClosed ρ (X ∩ Set.Iio d) ∧ IsRhoClosed ρ (X ∩ Set.Ici d) := by
  have C0 := (lemma_2_2_3_f0 p).1 C
  constructor
  · apply (lemma_2_2_3_f0 p).2
    intro x hx
    exact ⟨C0 x hx.1,relative_fOp_below_grid p D p hx.2⟩
  · apply (lemma_2_2_3_f0 p).2
    intro x hx
    have E := Ordinal.add_sub_cancel_of_le (show d≤x from hx.2)
    refine ⟨C0 x hx.1,?_⟩
    rw [←E,relative_fOp_shift_grid p D]
    exact (show d≤d+fOp ρ 0 (x-d) from le_self_add)

theorem relative_grid_wall_pad_cover {ρ d : O} (p : 0 < ρ) (D : ρ∣d)
    (W : Wall (rel1 ρ) d) {X Y : Set O} (low : X⊆Set.Iio d)
    (XL : IsRhoClosed ρ X) {g : O→O}
    (G : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) ((fun x=>d+x) '' Y) g)
    (B : ∀ x∈Y, d≤g (d+x)) (fixed : 0∈Y → g d=d) :
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (X ∪ (fun x=>d+x) '' Y)
      (fun x=>if x<d then x else g x) := by
  classical
  let H := (fun x : O=>d+x) '' Y
  let f (x : O) := if x<d then x else g x
  have Hlow (x : O) (hx : x∈H) : d≤x := by
    obtain ⟨z,_,rfl⟩ := hx
    exact le_self_add
  have Hgrow (x : O) (hx : x∈H) : d≤g x := by
    obtain ⟨z,zm,rfl⟩ := hx
    exact B _ zm
  have F0 (x : O) (hx : x∈X) : f x=x := if_pos (low hx)
  have F1 (x : O) (hx : x∈H) : f x=g x := if_neg (Hlow x hx).not_gt
  change IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (X∪H) f
  refine ⟨lemma_2_2_4_union XL G.1,⟨?_,?_⟩,?_⟩
  · intro x hx y hy xy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · rwa [F0 x hx,F0 y hy]
    · rw [F0 x hx,F1 y hy]
      exact (low hx).trans_le (Hgrow y hy)
    · exact False.elim ((low hy).not_ge ((Hlow x hx).trans xy.le))
    · rw [F1 x hx,F1 y hy]
      exact G.2.1.1 hx hy xy
  · intro x hx y hy i ip
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · rw [F0 x hx,F0 y hy]
    · rw [F0 x hx,F1 y hy]
      have L := relative_fOp_below_grid p D ip (low hx)
      exact iff_of_false (L.trans_le (Hlow y hy)).ne (L.trans_le (Hgrow y hy)).ne
    · rw [F1 x hx,F0 y hy]
      have above (z : O) (hz : d≤z) : d≤fOp ρ i z := by
        rw [←Ordinal.add_sub_cancel_of_le hz,relative_fOp_shift_grid p D]
        exact le_self_add
      exact iff_of_false (((low hy).trans_le (above x (Hlow x hx))).ne.symm)
        (((low hy).trans_le (above _ (Hgrow x hx))).ne.symm)
    · rw [F1 x hx,F1 y hy]
      exact G.2.1.2 x hx y hy i ip
  · intro x hx y hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · rw [F0 x hx,F0 y hy]; exact ⟨id,id⟩
    · rw [F0 x hx,F1 y hy]
      rcases (Hlow y hy).lt_or_eq with more|e
      · exact ⟨fun R=>(W x (low hx).le y more R).elim,
          fun R=>(W x (low hx).le y more (rel2_le_rel1 R)).elim⟩
      · obtain ⟨z,hz,ez⟩ := hy
        have zz : z=0 := add_left_cancel ((ez.trans e.symm).trans (add_zero d).symm)
        rw [←e,fixed (zz ▸ hz)]
        exact ⟨id,id⟩
    · rw [F1 x hx,F0 y hy]
      exact ⟨fun R=>((low hy).not_ge ((Hlow x hx).trans (rel1_le R))).elim,
        fun R=>((low hy).not_ge ((Hlow x hx).trans (rel2_le R))).elim⟩
    · rw [F1 x hx,F1 y hy]
      exact G.2.2 x hx y hy

def RelativeTailAgreement (ρ d b : O) : Prop :=
  ∀ x y, x < b → y < b →
    (rel1 ρ (d+x) (d+y) ↔ rel1 ρ x y) ∧
    (rel2 ρ (d+x) (d+y) ↔ rel2 ρ x y)

theorem relative_tail_conjugate_cover {ρ d b : O} (p : 0 < ρ) (D : ρ∣d)
    (E : RelativeTailAgreement ρ d b) {X : Set O} {g : O→O}
    (src : ∀ x∈X,x < b) (dst : ∀ x∈X,g x < b) :
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) X g ↔
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) ((fun x=>d+x) '' X)
      (fun z=>d+g (z-d)) := by
  have cancel (x : O) : (d+x)-d=x := Ordinal.add_sub_cancel d x
  constructor
  · intro G
    refine ⟨(relative_grid_tail_closed_iff p D _).2 G.1,⟨?_,?_⟩,?_⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ xy
      simp only [cancel]
      exact (add_lt_add_iff_left d).2 (G.2.1.1 hx hy ((add_lt_add_iff_left d).1 xy))
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ i ih
      simp only [cancel,relative_fOp_shift_grid p D,add_right_inj]
      exact G.2.1.2 x hx y hy i ih
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      simp only [cancel]
      have L := E x y (src x hx) (src y hy)
      have R := E (g x) (g y) (dst x hx) (dst y hy)
      exact ⟨fun h=>R.1.2 ((G.2.2 x hx y hy).1 (L.1.1 h)),
        fun h=>R.2.2 ((G.2.2 x hx y hy).2 (L.2.1 h))⟩
  · intro G
    have m (x : O) (hx : x∈X) : d+x∈(fun z=>d+z) '' X := ⟨x,hx,rfl⟩
    refine ⟨(relative_grid_tail_closed_iff p D _).1 G.1,⟨?_,?_⟩,?_⟩
    · intro x hx y hy xy
      have L := G.2.1.1 (m x hx) (m y hy) ((add_lt_add_iff_left d).2 xy)
      simp only [cancel] at L
      exact (add_lt_add_iff_left d).1 L
    · intro x hx y hy i ih
      have L := G.2.1.2 (d+x) (m x hx) (d+y) (m y hy) i ih
      simpa only [cancel,relative_fOp_shift_grid p D,add_right_inj] using L
    · intro x hx y hy
      have H := G.2.2 (d+x) (m x hx) (d+y) (m y hy)
      simp only [cancel] at H
      have L := E x y (src x hx) (src y hy)
      have R := E (g x) (g y) (dst x hx) (dst y hy)
      exact ⟨fun h=>R.1.1 (H.1 (L.1.2 h)),fun h=>R.2.1 (H.2 (L.2.2 h))⟩

theorem relative_tail_project_cover {ρ d b : O} (p : 0 < ρ) (D : ρ∣d)
    (E : RelativeTailAgreement ρ d b) {X : Set O} {g : O→O}
    (src : ∀ x∈X,x < b) (dst : ∀ x∈X,d≤g (d+x) ∧ g (d+x)<d+b)
    (G : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) ((fun x=>d+x) '' X) g) :
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) X (fun x=>g (d+x)-d) := by
  have gb (x : O) (hx : x∈X) : g (d+x)-d < b := (add_lt_add_iff_left d).1
    ((Ordinal.add_sub_cancel_of_le (dst x hx).1).trans_lt (dst x hx).2)
  apply (relative_tail_conjugate_cover p D E src gb).2
  have eq : Set.EqOn g (fun z=>d+(g (d+(z-d))-d)) ((fun x=>d+x) '' X) := by
    rintro _ ⟨x,hx,rfl⟩
    change g (d+x)=d+(g (d+((d+x)-d))-d)
    rw [Ordinal.add_sub_cancel,Ordinal.add_sub_cancel_of_le (dst x hx).1]
  refine ⟨G.1,⟨?_,?_⟩,?_⟩
  · intro x hx y hy xy
    rw [←eq hx,←eq hy]
    exact G.2.1.1 hx hy xy
  · intro x hx y hy i ih
    rw [←eq hx,←eq hy]
    exact G.2.1.2 x hx y hy i ih
  · intro x hx y hy
    rw [←eq hx,←eq hy]
    exact G.2.2 x hx y hy

end LogicUnity.CrossRepo.DotWilkenHeight
