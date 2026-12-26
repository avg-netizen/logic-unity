-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightRelativePullRestart; 187 of 207 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightRelativeGridRestart
import LogicUnity.CrossRepo.DotWilkenHeightRelativeRebase

/-! # DotWilkenHeightRelativePullRestart

9 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`shiftFin`, `lowerFin`, `coe_shiftFin`, `shiftFin_union`, `shiftFin_lowerFin`, `shiftFin_mem_iff`, `splitFin`,
`close_insert_zero`, `relative_tail_pull_iff`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Classical Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O Cover Pull Cof Up rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le rel2_le_rel1 rel1_refl)

open RnCarlson2016Part1Sec2

open RnKappaIndex (Wall)

noncomputable def shiftFin (d : O) (X : Finset O) : Finset O := X.image (d+·)

noncomputable def lowerFin (d : O) (X : Finset O) : Finset O := X.image (·-d)

theorem coe_shiftFin (d : O) (X : Finset O) :
    (↑(shiftFin d X):Set O)=(d+·) '' (↑X:Set O) := by
  ext z; exact Finset.mem_image

theorem shiftFin_union (d : O) (X Y : Finset O) :
    shiftFin d (X∪Y)=shiftFin d X∪shiftFin d Y := Finset.image_union ..

theorem shiftFin_lowerFin {d : O} {X : Finset O} (all : ∀ x∈X,d≤x) :
    shiftFin d (lowerFin d X)=X := by
  ext x
  simp only [shiftFin,lowerFin,Finset.mem_image]
  constructor
  · rintro ⟨y,⟨z,zm,rfl⟩,rfl⟩
    rwa [Ordinal.add_sub_cancel_of_le (all z zm)]
  · intro m
    exact ⟨x-d,⟨x,m,rfl⟩,Ordinal.add_sub_cancel_of_le (all x m)⟩

theorem shiftFin_mem_iff {d x : O} {X : Finset O} : d+x∈shiftFin d X ↔ x∈X := by
  simp only [shiftFin,Finset.mem_image,add_right_inj]
  exact ⟨fun ⟨y,hy,e⟩=>e ▸ hy,fun h=>⟨x,h,rfl⟩⟩

theorem splitFin (X : Finset O) (d : O) :
    X.filter (·<d) ∪ X.filter (d≤·)=X := by
  ext x
  simp only [Finset.mem_union,Finset.mem_filter]
  exact ⟨fun h=>h.elim And.left And.left,fun h=>(lt_or_ge x d).imp (And.intro h) (And.intro h)⟩

theorem close_insert_zero {ρ : O} (p : 0<ρ) {X : Finset O}
    (C : IsRhoClosed ρ (↑X:Set O)) : IsRhoClosed ρ (↑(insert 0 X):Set O) := by
  apply (lemma_2_2_3_f0 p).2
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|m
  · rw [(fOp_zero_eq_self_iff_dvd p).2 (dvd_zero _)]
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem ((lemma_2_2_3_f0 p).1 C x m)

theorem relative_tail_pull_iff {ρ d a b : O} (p : 0<ρ) (D : ρ∣d)
    (W : Wall (rel1 ρ) d) (E : RelativeTailAgreement ρ d b)
    (a0 : 0<a) (ab : a≤b)
    {q Q : O→O→Prop}
    (S : ∀ y z,a≤y → y<b → z<a → (Q (d+y) (d+z) ↔ q y z)) :
    Pull ρ (rel1 ρ) (rel2 ρ) (d+a) (d+b) Q ↔
    Pull ρ (rel1 ρ) (rel2 ρ) a b q := by
  constructor
  · intro pull X Y xa yb cl
    let A := shiftFin d (insert 0 X)
    let B := shiftFin d Y
    have AZ : d∈A := by
      change d∈shiftFin d (insert 0 X)
      exact Finset.mem_image.mpr ⟨0,Finset.mem_insert_self _ _,add_zero d⟩
    have C : IsRhoClosed ρ (↑(A∪B):Set O) := by
      change IsRhoClosed ρ (↑(shiftFin d (insert 0 X)∪shiftFin d Y):Set O)
      rw [←shiftFin_union,Finset.insert_union,coe_shiftFin]
      exact (relative_grid_tail_closed_iff p D _).2 (close_insert_zero p cl)
    have aA (z : O) (hz : z∈A) : z<d+a := by
      obtain ⟨x,hm,rfl⟩ := Finset.mem_image.mp hz
      exact (add_lt_add_iff_left d).2 ((Finset.mem_insert.mp hm).elim
        (fun e=>e.symm ▸ a0) (xa x))
    have bB (z : O) (hz : z∈B) : d+a≤z ∧ z<d+b := by
      obtain ⟨y,hm,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨(add_le_add_iff_left d).2 (yb y hm).1,(add_lt_add_iff_left d).2 (yb y hm).2⟩
    obtain ⟨g,G,sep,lim,side⟩ := pull A B aA bB C
    have sub : shiftFin d (X∪Y)⊆A∪B := by
      intro x hx
      rw [shiftFin_union] at hx
      rcases Finset.mem_union.mp hx with hx|hx
      · obtain ⟨z,zm,rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem zm))
      · exact Finset.mem_union_right _ hx
    have shCl : IsRhoClosed ρ ((d+·) '' (↑(X∪Y):Set O)) :=
      (relative_grid_tail_closed_iff p D _).2 cl
    have G' : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) ((d+·) '' (↑(X∪Y):Set O)) g := by
      apply covering_of_subset_closed shCl _ G.1
      rw [←coe_shiftFin]
      exact sub
    have dom (x : O) (hx : x∈X∪Y) : x<b :=
      (Finset.mem_union.mp hx).elim (fun h=>(xa x h).trans_le ab) (fun h=>(yb x h).2)
    have dst (x : O) (hx : x∈X∪Y) : d≤g (d+x) ∧ g (d+x)<d+b := by
      rcases Finset.mem_union.mp hx with h|h
      · have hm : d+x∈A := Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem h)
        rw [G.2 _ hm]
        exact ⟨le_self_add,(aA _ hm).trans_le ((add_le_add_iff_left _).2 ab)⟩
      · have hm : d+x∈B := Finset.mem_image_of_mem _ h
        exact ⟨(sep _ AZ _ hm).le,(lim _ hm).trans_le ((add_le_add_iff_left _).2 ab)⟩
    let j (x : O) := g (d+x)-d
    have J := relative_tail_project_cover p D E dom dst G'
    have je (x : O) (hx : x∈X∪Y) : d+j x=g (d+x) :=
      Ordinal.add_sub_cancel_of_le (dst x hx).1
    have jfix (x : O) (hx : x∈X) : j x=x := by
      change g (d+x)-d=x
      rw [G.2 _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hx)),Ordinal.add_sub_cancel]
    have jlim (y : O) (hy : y∈Y) : j y<a := (add_lt_add_iff_left d).1
      ((je y (Finset.mem_union_right _ hy)).trans_lt (lim _ (Finset.mem_image_of_mem _ hy)))
    refine ⟨j,⟨J,jfix⟩,?_,jlim,?_⟩
    · intro x hx y hy
      apply (add_lt_add_iff_left d).1
      rw [je y (Finset.mem_union_right _ hy)]
      exact sep _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hx)) _
        (Finset.mem_image_of_mem _ hy)
    · intro y hy
      apply (S y (j y) (yb y hy).1 (yb y hy).2 (jlim y hy)).1
      rw [je y (Finset.mem_union_right _ hy)]
      exact side _ (Finset.mem_image_of_mem _ hy)
  · intro pull X Y xa yb cl
    let X0 := X.filter (·<d)
    let X1 := X.filter (d≤·)
    let U := lowerFin d X1
    let V := lowerFin d Y
    have eX : X0∪X1=X := splitFin X d
    have e1 : shiftFin d U=X1 := shiftFin_lowerFin (fun _ h=>(Finset.mem_filter.mp h).2)
    have eY : shiftFin d V=Y := shiftFin_lowerFin (fun _ h=>le_self_add.trans (yb _ h).1)
    have e (x : O) (h : d≤x) : d+(x-d)=x := Ordinal.add_sub_cancel_of_le h
    have xa' (x : O) (hx : x∈U) : x<a := by
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨zm,zd⟩ := Finset.mem_filter.mp hz
      exact (add_lt_add_iff_left d).1 ((e _ zd).trans_lt (xa _ zm))
    have yb' (y : O) (hy : y∈V) : a≤y ∧ y<b := by
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      have Z := e _ (le_self_add.trans (yb _ hz).1)
      exact ⟨(add_le_add_iff_left d).1 ((yb _ hz).1.trans_eq Z.symm),
        (add_lt_add_iff_left d).1 (Z.trans_lt (yb _ hz).2)⟩
    obtain ⟨C0,C1⟩ := relative_split_tail_closed p D cl
    have E0 : ((↑(X∪Y):Set O)∩Set.Iio d)=(↑X0:Set O) := by
      ext z
      simp only [Set.mem_inter_iff,Set.mem_Iio,Finset.mem_coe,Finset.mem_union,Finset.mem_filter,X0]
      exact ⟨fun ⟨h,l⟩=>⟨h.elim id (fun y=>(l.not_ge (le_self_add.trans (yb z y).1)).elim),l⟩,
        fun ⟨h,l⟩=>⟨Or.inl h,l⟩⟩
    have E1 : ((↑(X∪Y):Set O)∩Set.Ici d)=(↑(X1∪Y):Set O) := by
      ext z
      simp only [Set.mem_inter_iff,Set.mem_Ici,Finset.mem_coe,Finset.mem_union,Finset.mem_filter,X1]
      exact ⟨fun ⟨h,l⟩=>h.imp (fun h=>⟨h,l⟩) id,
        fun h=>h.elim (fun ⟨m,l⟩=>⟨Or.inl m,l⟩) (fun m=>⟨Or.inr m,le_self_add.trans (yb _ m).1⟩)⟩
    rw [E0] at C0
    rw [E1,←e1,←eY,←shiftFin_union,coe_shiftFin] at C1
    have S0 : IsRhoClosed ρ (↑(insert 0 U∪V):Set O) := by
      rw [Finset.insert_union]
      exact close_insert_zero p ((relative_grid_tail_closed_iff p D _).1 C1)
    obtain ⟨g,G,sep,lim,side⟩ := pull (insert 0 U) V
      (fun z hz=>(Finset.mem_insert.mp hz).elim (fun e=>e.symm ▸ a0) (xa' z)) yb' S0
    have span (z : O) (hz : z∈insert 0 U∪V) : z<b :=
      (Finset.mem_union.mp hz).elim (fun h=>
        ((Finset.mem_insert.mp h).elim (fun e=>e.symm ▸ a0) (xa' z)).trans_le ab)
        (fun h=>(yb' _ h).2)
    have rng (z : O) (hz : z∈insert 0 U∪V) : g z<b := by
      rcases Finset.mem_union.mp hz with h|h
      · rw [G.2 _ h]
        exact span _ hz
      · exact (lim _ h).trans_le ab
    let I := (↑(insert 0 U∪V):Set O)
    let h (z : O) := d+g (z-d)
    have P : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) ((d+·) '' I) h :=
      (relative_tail_conjugate_cover p D E span rng).1 G.1
    have C' : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) ((↑X0:Set O) ∪ (d+·) '' I)
      (fun z=>if z<d then z else h z) := 
      relative_grid_wall_pad_cover p D W (fun z hz=>(Finset.mem_filter.mp hz).2)
        C0 P (fun _ _=>le_self_add) (fun _=>by
          change d+g (d-d)=d
          rw [Ordinal.sub_self,G.2 0 (Finset.mem_insert_self _ _),add_zero])
    have Include : (↑(X∪Y):Set O) ⊆ (↑X0:Set O)∪(d+·) '' I := by
      intro z hz
      rcases Finset.mem_union.mp hz with zz|zz
      · by_cases l : z<d
        · exact Or.inl (Finset.mem_filter.mpr ⟨zz,l⟩)
        · have Z : z-d∈U := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨zz,(not_lt.mp l)⟩)
          exact Or.inr ⟨z-d,Finset.mem_union_left _ (Finset.mem_insert_of_mem Z),e z (not_lt.mp l)⟩
      · have zd := le_self_add.trans (yb _ zz).1
        exact Or.inr ⟨z-d,Finset.mem_union_right _ (Finset.mem_image_of_mem _ zz),e z zd⟩
    let j (z : O) := if z<d then z else h z
    have J := covering_of_subset_closed cl Include C'
    have jx (x : O) (hx : x∈X) : j x=x := by
      by_cases xd : x<d
      · exact if_pos xd
      · change (if x<d then x else h x)=x
        have Z : x-d∈U := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,(not_lt.mp xd)⟩)
        rw [if_neg xd]
        change d+g (x-d)=x
        rw [G.2 _ (Finset.mem_insert_of_mem Z),e x (not_lt.mp xd)]
    have jy (y : O) (hy : y∈Y) : j y=d+g (y-d) := if_neg (le_self_add.trans (yb y hy).1).not_gt
    have YV (y : O) (hy : y∈Y) : y-d∈V := Finset.mem_image_of_mem _ hy
    have jl (y : O) (hy : y∈Y) : j y<d+a :=
      (jy y hy).trans_lt ((add_lt_add_iff_left d).2 (lim _ (YV y hy)))
    refine ⟨j,⟨J,jx⟩,?_,jl,?_⟩
    · intro x hx y hy
      rw [←jx x hx]
      exact J.2.1.1 (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hy)
        ((xa x hx).trans_le (yb y hy).1)
    · intro y hy
      rw [jy y hy]
      have R := (S _ _ (yb' _ (YV y hy)).1 (yb' _ (YV y hy)).2 (lim _ (YV y hy))).2
        (side _ (YV y hy))
      rwa [e y (le_self_add.trans (yb y hy).1)] at R

end LogicUnity.CrossRepo.DotWilkenHeight
