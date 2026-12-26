-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightRelativeUpRestart; 205 of 220 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightRelativePullRestart

/-! # DotWilkenHeightRelativeUpRestart

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`relative_tail_up_iff`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Classical Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O Cover Pull Cof Up rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le rel2_le_rel1 rel1_refl)

open RnCarlson2016Part1Sec2

open RnKappaIndex (Wall)

theorem relative_tail_cof_iff {ρ d b a : O} (p : 0 < ρ) (D : ρ∣d)
    (E : RelativeTailAgreement ρ d b) (a0 : 0 < a) (ab : a≤b)
    {X Y : Finset O} (xb : ∀ x∈X,x<b) (yb : ∀ y∈Y,y<b) :
    Cof ρ (rel1 ρ) (rel2 ρ) (shiftFin d X) (shiftFin d Y) (d+a) ↔
    Cof ρ (rel1 ρ) (rel2 ρ) X Y a := by
  have mem (z : O) (h : z∈X∪Y) : d+z∈shiftFin d X∪shiftFin d Y := by
    rw [←shiftFin_union]
    exact shiftFin_mem_iff.2 h
  have src (z : O) (h : z∈X∪Y) : z<b := (Finset.mem_union.mp h).elim (xb z) (yb z)
  constructor
  · intro C u ua
    obtain ⟨g,G,L⟩ := C (d+u) ((add_lt_add_iff_left d).2 ua)
    have G' : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) ((d+·) '' (↑(X∪Y):Set O)) g := by
      rw [←coe_shiftFin,shiftFin_union]
      exact G.1
    have dst (z : O) (h : z∈X∪Y) : d≤g (d+z) ∧ g (d+z)<d+b := by
      rcases Finset.mem_union.mp h with h|h
      · rw [G.2 _ (shiftFin_mem_iff.2 h)]
        exact ⟨le_self_add,(add_lt_add_iff_left d).2 (xb _ h)⟩
      · have B := L _ (shiftFin_mem_iff.2 h)
        exact ⟨le_self_add.trans B.1.le,B.2.trans_le ((add_le_add_iff_left d).2 ab)⟩
    let f (z : O) := g (d+z)-d
    refine ⟨f,⟨relative_tail_project_cover p D E src dst G',?_⟩,?_⟩
    · intro x hx
      change g (d+x)-d=x
      rw [G.2 _ (shiftFin_mem_iff.2 hx),Ordinal.add_sub_cancel]
    · intro y hy
      have B := L _ (shiftFin_mem_iff.2 hy)
      have F : d+f y=g (d+y) := Ordinal.add_sub_cancel_of_le (le_self_add.trans B.1.le)
      exact ⟨(add_lt_add_iff_left d).1 (B.1.trans_eq F.symm),
        (add_lt_add_iff_left d).1 (F.trans_lt B.2)⟩
  · intro C u ua
    let t := u-d
    have ta : t<a := by
      by_cases le : d≤u
      · exact (add_lt_add_iff_left d).1 ((Ordinal.add_sub_cancel_of_le le).trans_lt ua)
      · change u-d<a
        rw [Ordinal.sub_eq_zero_iff_le.2 (lt_of_not_ge le).le]
        exact a0
    have ut : u≤d+t := by
      by_cases le : d≤u
      · exact (Ordinal.add_sub_cancel_of_le le).symm.le
      · exact (lt_of_not_ge le).le.trans le_self_add
    obtain ⟨g,G,L⟩ := C t ta
    have dst (z : O) (h : z∈X∪Y) : g z<b := by
      rcases Finset.mem_union.mp h with h|h
      · rw [G.2 _ h]; exact xb _ h
      · exact (L _ h).2.trans_le ab
    let f (z : O) := d+g (z-d)
    have Fc := (relative_tail_conjugate_cover p D E src dst).1 G.1
    rw [←coe_shiftFin,shiftFin_union] at Fc
    refine ⟨f,⟨Fc,?_⟩,?_⟩
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      change d+g ((d+z)-d)=d+z
      rw [Ordinal.add_sub_cancel,G.2 _ hz]
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      change u<d+g ((d+z)-d) ∧ d+g ((d+z)-d)<d+a
      rw [Ordinal.add_sub_cancel]
      exact ⟨ut.trans_lt ((add_lt_add_iff_left d).2 (L z hz).1),
        (add_lt_add_iff_left d).2 (L z hz).2⟩

theorem relative_tail_up_iff {ρ d a b : O} (p : 0<ρ) (D : ρ∣d)
    (W : Wall (rel1 ρ) d) (E : RelativeTailAgreement ρ d b)
    (a0 : 0<a) (ab : a≤b) :
    Up ρ (rel1 ρ) (rel2 ρ) (d+a) (d+b) ↔
    Up ρ (rel1 ρ) (rel2 ρ) a b := by
  have b0 := a0.trans_le ab
  constructor
  · intro up X Y xa ya cx cy sep cof
    have C := (relative_tail_cof_iff p D E a0 ab
      (fun x h=>(xa x h).trans_le ab) (fun y h=>(ya y h).trans_le ab)).2 cof
    have xc : IsRhoClosed ρ (↑(shiftFin d X):Set O) := by
      rw [coe_shiftFin]; exact (relative_grid_tail_closed_iff p D _).2 cx
    have yc : IsRhoClosed ρ (↑(shiftFin d Y):Set O) := by
      rw [coe_shiftFin]; exact (relative_grid_tail_closed_iff p D _).2 cy
    have xA : ∀ x∈shiftFin d X,x<d+a := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact (add_lt_add_iff_left d).2 (xa _ hz)
    have yA : ∀ y∈shiftFin d Y,y<d+a := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      exact (add_lt_add_iff_left d).2 (ya _ hz)
    have xy : ∀ x∈shiftFin d X,∀ y∈shiftFin d Y,x<y := by
      intro x hx y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
      exact (add_lt_add_iff_left d).2 (sep _ hz _ hw)
    exact (relative_tail_cof_iff p D E b0 le_rfl
      (fun x h=>(xa x h).trans_le ab) (fun y h=>(ya y h).trans_le ab)).1
      (up _ _ xA yA xc yc xy C)
  · intro up X Y xa ya cx cy sep cof
    have da := lt_add_of_pos_right d a0
    obtain ⟨g,G,gm,Gcl,C⟩ := relative_cofinal_rebase p cy cof da
    let Z := Y.image g
    let X0 := X.filter (·<d)
    let X1 := X.filter (d≤·)
    let U := lowerFin d X1
    let V := lowerFin d Z
    have zd (z : O) (hz : z∈Z) : d<z ∧ z<d+a := by
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact gm y hy
    have e1 : shiftFin d U=X1 := shiftFin_lowerFin (fun _ h=>(Finset.mem_filter.mp h).2)
    have eZ : shiftFin d V=Z := shiftFin_lowerFin (fun _ h=>(zd _ h).1.le)
    have xU (x : O) (h : x∈U) : x<a := by
      obtain ⟨z,zm,rfl⟩ := Finset.mem_image.mp h
      have M := Finset.mem_filter.mp zm
      exact (add_lt_add_iff_left d).1 ((Ordinal.add_sub_cancel_of_le M.2).trans_lt (xa _ M.1))
    have yV (y : O) (hy : y∈V) : 0<y ∧ y<a := by
      obtain ⟨z,zm,rfl⟩ := Finset.mem_image.mp hy
      have M := zd _ zm
      have E := Ordinal.add_sub_cancel_of_le M.1.le
      exact ⟨(add_lt_add_iff_left d).1 ((add_zero d).trans_lt (M.1.trans_eq E.symm)),
        (add_lt_add_iff_left d).1 (E.trans_lt M.2)⟩
    obtain ⟨CX0,CX1⟩ := relative_split_tail_closed p D cx
    have C0 : IsRhoClosed ρ (↑X0:Set O) := by
      have e : (↑X0:Set O)=(↑X:Set O)∩Set.Iio d := by ext x; simp [X0]
      rw [e]; exact CX0
    have C1 : IsRhoClosed ρ (↑X1:Set O) := by
      have e : (↑X1:Set O)=(↑X:Set O)∩Set.Ici d := by ext x; simp [X1]
      rw [e]; exact CX1
    have CU : IsRhoClosed ρ (↑U:Set O) := by
      apply (relative_grid_tail_closed_iff p D _).1
      rw [←coe_shiftFin,e1]
      exact C1
    have CV : IsRhoClosed ρ (↑V:Set O) := by
      apply (relative_grid_tail_closed_iff p D _).1
      rw [←coe_shiftFin,eZ]
      exact Gcl
    have src : ∀ x∈U,∀ y∈V,x<y := by
      intro x hx y hy
      have wx : d+x∈X1 := e1 ▸ shiftFin_mem_iff.2 hx
      have wy : d+y∈Z := eZ ▸ shiftFin_mem_iff.2 hy
      obtain ⟨z,zm,eq⟩ := Finset.mem_image.mp wy
      have tx := (Finset.mem_filter.mp wx).1
      apply (add_lt_add_iff_left d).1
      rw [←eq,←G.2 _ tx]
      exact G.1.2.1.1 (Finset.mem_union_left _ tx) (Finset.mem_union_right _ zm) (sep _ tx _ zm)
    have Habs : Cof ρ (rel1 ρ) (rel2 ρ) X1 Z (d+a) := by
      intro u ua
      obtain ⟨f,F,Fb⟩ := C u ua
      have cu : IsRhoClosed ρ (↑(X1∪Z):Set O) := by
        rw [Finset.coe_union]
        exact lemma_2_2_4_union C1 Gcl
      refine ⟨f,⟨covering_of_subset_closed cu ?_ F.1,
        fun x hx=>F.2 _ (Finset.mem_filter.mp hx).1⟩,Fb⟩
      intro x hx
      exact Finset.mem_union.mpr ((Finset.mem_union.mp hx).imp (fun h=>(Finset.mem_filter.mp h).1) id)
    have coverA := (relative_tail_cof_iff p D E a0 ab
      (fun x hx=>(xU _ hx).trans_le ab) (fun y hy=>(yV _ hy).2.trans_le ab)).1
      (e1.symm ▸ eZ.symm ▸ Habs)
    have R := up U V xU (fun _ h=>(yV _ h).2) CU CV src coverA
    have coverB := (relative_tail_cof_iff p D E b0 le_rfl
      (fun x hx=>(xU _ hx).trans_le ab) (fun y hy=>(yV _ hy).2.trans_le ab)).2 R
    rw [e1,eZ] at coverB
    intro w wb
    have mx : max d w<d+b := max_lt (lt_add_of_pos_right _ b0) wb
    obtain ⟨f,F,Fb⟩ := coverB (max d w) mx
    have srcE : (↑(X1∪Z):Set O)=(d+·) '' (↑(U∪V):Set O) := by
      rw [←coe_shiftFin,shiftFin_union,e1,eZ]
    have fT : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) ((d+·) '' (↑(U∪V):Set O)) f :=
      srcE ▸ F.1
    have fD (x : O) (hx : x∈U∪V) : d≤f (d+x) := by
      rcases Finset.mem_union.mp hx with h|h
      · have H : d+x∈X1 := e1 ▸ shiftFin_mem_iff.2 h
        rw [F.2 _ H]
        exact le_self_add
      · have H : d+x∈Z := eZ ▸ shiftFin_mem_iff.2 h
        exact (le_max_left d w).trans (Fb _ H).1.le
    have f0 (h : 0∈U∪V) : f d=d := by
      have H := (Finset.mem_union.mp h).resolve_right
        (fun z=>(lt_irrefl (0:O) (yV _ z).1))
      have e : d+0∈X1 := e1 ▸ shiftFin_mem_iff.2 H
      rw [add_zero] at e
      exact F.2 _ e
    let j (z : O) := if z<d then z else f z
    have J := relative_grid_wall_pad_cover p D W
      (fun x (hx : x∈(↑X0:Set O))=>(Finset.mem_filter.mp hx).2) C0 fT fD f0
    have Jal : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑(X∪Z):Set O) j := by
      rw [←splitFin X d, Finset.union_assoc]
      have Eq : (↑(X0∪(X1∪Z)):Set O)=(↑X0:Set O)∪(d+·) '' (↑(U∪V):Set O) := by
        rw [←srcE,Finset.coe_union]
      exact Eq.symm ▸ J
    have GX : g '' (↑(X∪Y):Set O) ⊆ ↑(X∪Z) := by
      rintro y ⟨x,hx,rfl⟩
      rcases Finset.mem_union.mp hx with hx|hy
      · rw [G.2 _ hx]
        exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
    refine ⟨j ∘ g,⟨lemma_2_9_1 G.1 GX Jal,?_⟩,?_⟩
    · intro x hx
      change j (g x)=x
      rw [G.2 _ hx]
      by_cases l : x<d
      · exact if_pos l
      · change (if x<d then x else f x)=x
        rw [if_neg l]
        exact F.2 _ (Finset.mem_filter.mpr ⟨hx,(not_lt.mp l)⟩)
    · intro y hy
      have Hz := Finset.mem_image_of_mem g hy
      have Hd := (zd _ Hz).1
      change (w< (if g y<d then g y else f (g y))) ∧ (if g y<d then g y else f (g y))<d+b
      rw [if_neg Hd.not_gt]
      exact ⟨(le_max_right d w).trans_lt (Fb _ Hz).1,(Fb _ Hz).2⟩

end LogicUnity.CrossRepo.DotWilkenHeight
