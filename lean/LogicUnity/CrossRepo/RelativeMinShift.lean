import LogicUnity.CrossRepo.DotWilkenHeightRelativeRestart

/-! Relative `≤₁`-minimal points: first laws toward translation at a relative minimum.

`rel1 ρ`, `rel2 ρ` are Carlson's relative rows (`DotAnswerCoreWallRelative`).  Dot's restart law
(`relative_grid_restart`) translates both rows at a divisible relative *hard wall*.  The pure
theory also translates at every `≤₁`-minimal point (`RnCarlsonRecurrence.min1_shift_iff`), and
that is what gives the length of a component.  This module starts the relative version.

* `rel2_eq_of_min1`: a relative `≤₁`-minimal point has no proper outgoing relative row-two edge.
* `no_rel1_across_min1`, `no_rel2_across_min1`: no relative edge crosses a relative minimum
  from strictly below.
* `min1_dvd_of_reach`: a relative minimum with a proper reach is divisible by `ρ`. -/

namespace LogicUnity.CrossRepo.RelativeMinShift

open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O Cover Pull Cof Up rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le
  rel2_le_rel1 rel1_refl proper_rel1_dvd)
open RnKappaIndex (Min1)
open RnCarlson2016Part1Sec2
open LogicUnity.CrossRepo.DotWilkenHeight

/-- **A relative `≤₁`-minimal point has no proper outgoing relative row-two edge.** -/
theorem rel2_eq_of_min1 {ρ a b : O} (p : 0 < ρ) (m : Min1 (rel1 ρ) a) (r : rel2 ρ a b) :
    a = b := by
  obtain ⟨ab, -, pull⟩ := rel2_spec.1 r
  rcases ab.lt_or_eq with lt | e
  · exfalso
    have dv : ρ ∣ a := proper_rel1_dvd p lt (rel2_le_rel1 r)
    have cl : IsRhoClosed ρ (↑((∅ : Finset O) ∪ {a}) : Set O) := by
      refine (lemma_2_2_3_f0 p).2 fun x hx => ?_
      have xa : x = a := by simpa using hx
      rw [xa, (fOp_zero_eq_self_iff_dvd p).2 dv]
      simp
    obtain ⟨h, -, -, below, side⟩ := pull ∅ {a} (by simp) (by simpa using lt) cl
    have ha : h a < a := below a (by simp)
    exact m (h a) ha (side a (by simp) (rel2_le_rel1 r))
  · exact e

/-- No relative row-one edge crosses a relative minimum from strictly below. -/
theorem no_rel1_across_min1 {ρ u a y : O} (m : Min1 (rel1 ρ) a) (ua : u < a) (ay : a ≤ y) :
    ¬ rel1 ρ u y := fun r => m u ua (relative_first_between ua.le ay r)

/-- No relative row-two edge crosses a relative minimum from strictly below. -/
theorem no_rel2_across_min1 {ρ u a y : O} (m : Min1 (rel1 ρ) a) (ua : u < a) (ay : a ≤ y) :
    ¬ rel2 ρ u y := fun r => no_rel1_across_min1 m ua ay (rel2_le_rel1 r)

/-- A relative minimum with a proper reach is divisible by `ρ`. -/
theorem min1_dvd_of_reach {ρ a b : O} (p : 0 < ρ) (ab : a < b) (r : rel1 ρ a b) : ρ ∣ a :=
  proper_rel1_dvd p ab r

/-- **Padding a tail cover at a relative minimum.**  A covering of a set translated above the
divisible relative minimum `d`, extended by the identity on a closed set below `d`, is a
covering.  This is Dot's `relative_grid_wall_pad_cover` with "hard wall" weakened to
"`≤₁`-minimal": the only relations between the two parts would cross `d` from strictly below. -/
theorem min1_pad_cover {ρ d : O} (p : 0 < ρ) (D : ρ∣d)
    (M : Min1 (rel1 ρ) d) {X Y : Set O} (low : X⊆Set.Iio d)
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
      · exact ⟨fun R=>(no_rel1_across_min1 M (low hx) more.le R).elim,
          fun R=>(no_rel2_across_min1 M (low hx) more.le R).elim⟩
      · obtain ⟨z,hz,ez⟩ := hy
        have zz : z=0 := add_left_cancel ((ez.trans e.symm).trans (add_zero d).symm)
        rw [←e,fixed (zz ▸ hz)]
        exact ⟨id,id⟩
    · rw [F1 x hx,F0 y hy]
      exact ⟨fun R=>((low hy).not_ge ((Hlow x hx).trans (rel1_le R))).elim,
        fun R=>((low hy).not_ge ((Hlow x hx).trans (rel2_le R))).elim⟩
    · rw [F1 x hx,F1 y hy]
      exact G.2.2 x hx y hy

/-! ### Tail agreement for positive offsets -/

/-- The two relative rows agree with their translates by `d` on positive offsets below `b`. -/
def PosTail (ρ d b : O) : Prop :=
  ∀ x y, 0 < x → x < b → y < b →
    (rel1 ρ (d+x) (d+y) ↔ rel1 ρ x y) ∧ (rel2 ρ (d+x) (d+y) ↔ rel2 ρ x y)

theorem rel1_zero_eq {ρ y : O} (p : 0 < ρ) (h : rel1 ρ 0 y) : y = 0 := by
  by_contra n
  exact lt_irrefl _ (strict_rel1_pos p (pos_iff_ne_zero.2 n) h)

/-- A covering, conjugated by the translation by a relative minimum `d`, is a covering, when it
fixes the base point and keeps the reach of `d`. -/
theorem pos_conjugate_cover {ρ d b : O} (p : 0 < ρ) (D : ρ ∣ d) (M : Min1 (rel1 ρ) d)
    (E : PosTail ρ d b) {X : Set O} {g : O → O}
    (src : ∀ x ∈ X, x < b) (dst : ∀ x ∈ X, g x < b)
    (base : 0 ∈ X → g 0 = 0)
    (keep : 0 ∈ X → ∀ y ∈ X, rel1 ρ d (d+y) → rel1 ρ d (d+g y))
    (G : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) X g) :
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) ((fun x => d+x) '' X) (fun z => d+g (z-d)) := by
  have cancel (x : O) : (d+x)-d=x := Ordinal.add_sub_cancel d x
  refine ⟨(relative_grid_tail_closed_iff p D _).2 G.1,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ xy
    simp only [cancel]
    exact (add_lt_add_iff_left d).2 (G.2.1.1 hx hy ((add_lt_add_iff_left d).1 xy))
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ i ih
    simp only [cancel,relative_fOp_shift_grid p D,add_right_inj]
    exact G.2.1.2 x hx y hy i ih
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    simp only [cancel]
    rcases eq_zero_or_pos x with x0 | xp
    · subst x0
      have g0 := base hx
      constructor
      · intro h
        rw [g0,add_zero]
        rw [add_zero] at h
        exact keep hx y hy h
      · intro h
        rw [add_zero] at h
        have e : d+0=d+y := by rw [add_zero]; exact rel2_eq_of_min1 p M h
        have y0 : y=0 := (add_left_cancel e).symm
        subst y0
        exact rel2_refl _ _
    · have L := E x y xp (src x hx) (src y hy)
      constructor
      · intro h
        have r := (G.2.2 x hx y hy).1 (L.1.1 h)
        rcases eq_zero_or_pos (g x) with z | gp
        · rw [z] at r
          rw [z,rel1_zero_eq p r]
          exact rel1_refl _ _
        · exact (E (g x) (g y) gp (dst x hx) (dst y hy)).1.2 r
      · intro h
        have r := (G.2.2 x hx y hy).2 (L.2.1 h)
        rcases eq_zero_or_pos (g x) with z | gp
        · rw [z] at r
          rw [z,rel1_zero_eq p (rel2_le_rel1 r)]
          exact rel2_refl _ _
        · exact (E (g x) (g y) gp (dst x hx) (dst y hy)).2.2 r

/-- A covering of a translated set that keeps positive offsets positive projects to a covering. -/
theorem pos_project_cover {ρ d b : O} (p : 0 < ρ) (D : ρ ∣ d) (E : PosTail ρ d b)
    {X : Set O} {g : O → O} (src : ∀ x ∈ X, x < b)
    (dst : ∀ x ∈ X, d ≤ g (d+x) ∧ g (d+x) < d+b) (pos : ∀ x ∈ X, 0 < x → d < g (d+x))
    (G : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) ((fun x => d+x) '' X) g) :
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) X (fun x => g (d+x)-d) := by
  have m (x : O) (hx : x ∈ X) : d+x ∈ (fun z => d+z) '' X := ⟨x,hx,rfl⟩
  have je (x : O) (hx : x ∈ X) : d+(g (d+x)-d)=g (d+x) :=
    Ordinal.add_sub_cancel_of_le (dst x hx).1
  have jb (x : O) (hx : x ∈ X) : g (d+x)-d < b :=
    (add_lt_add_iff_left d).1 ((je x hx).trans_lt (dst x hx).2)
  refine ⟨(relative_grid_tail_closed_iff p D _).1 G.1,⟨?_,?_⟩,?_⟩
  · intro x hx y hy xy
    have L := G.2.1.1 (m x hx) (m y hy) ((add_lt_add_iff_left d).2 xy)
    apply (add_lt_add_iff_left d).1
    rw [je x hx,je y hy]
    exact L
  · intro x hx y hy i ih
    have L := G.2.1.2 (d+x) (m x hx) (d+y) (m y hy) i ih
    rw [relative_fOp_shift_grid p D,add_right_inj] at L
    have e1 : fOp ρ i (g (d+x))=d+fOp ρ i (g (d+x)-d) := by
      conv_lhs => rw [← je x hx]
      exact relative_fOp_shift_grid p D i _
    refine L.trans ?_
    rw [e1]
    exact ⟨fun h => add_left_cancel (h.trans (je y hy).symm),fun h => by rw [h,je y hy]⟩
  · intro x hx y hy
    have H := G.2.2 (d+x) (m x hx) (d+y) (m y hy)
    rcases eq_zero_or_pos x with x0 | xp
    · subst x0
      constructor
      · intro h
        have y0 := rel1_zero_eq p h
        subst y0
        exact rel1_refl _ _
      · intro h
        have y0 := rel1_zero_eq p (rel2_le_rel1 h)
        subst y0
        exact rel2_refl _ _
    · have L := E x y xp (src x hx) (src y hy)
      have jp : 0 < g (d+x)-d := (add_lt_add_iff_left d).1 (by
        rw [add_zero,je x hx]
        exact pos x hx xp)
      have R := E _ _ jp (jb x hx) (jb y hy)
      rw [je x hx,je y hy] at R
      exact ⟨fun h => R.1.1 (H.1 (L.1.2 h)),fun h => R.2.1 (H.2 (L.2.2 h))⟩

/-- **Transport of pulls across a relative minimum.** -/
theorem min1_tail_pull_iff {ρ d a b : O} (p : 0<ρ) (D : ρ∣d)
    (M : Min1 (rel1 ρ) d) (E : PosTail ρ d b)
    (a0 : 0<a) (ab : a≤b)
    {q Q : O→O→Prop}
    (S : ∀ y z,a≤y → y<b → 0<z → z<a → (Q (d+y) (d+z) ↔ q y z)) :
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
    have jpos (x : O) (hx : x∈X∪Y) (xp : 0<x) : d<g (d+x) := by
      rcases Finset.mem_union.mp hx with h|h
      · rw [G.2 _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem h))]
        exact lt_add_of_pos_right d xp
      · exact sep _ AZ _ (Finset.mem_image_of_mem _ h)
    have J := pos_project_cover p D E dom dst jpos G'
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
      have jp : 0<j y := (add_lt_add_iff_left d).1 (by
        rw [add_zero,je y (Finset.mem_union_right _ hy)]
        exact sep _ AZ _ (Finset.mem_image_of_mem _ hy))
      apply (S y (j y) (yb y hy).1 (yb y hy).2 jp (jlim y hy)).1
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
      pos_conjugate_cover p D M E span rng (fun _=>G.2 0 (Finset.mem_insert_self _ _))
        (fun _ y hy r=>by
          rcases Finset.mem_union.mp hy with h|h
          · rw [G.2 _ h]; exact r
          · exact relative_first_between le_self_add
              ((add_le_add_iff_left d).2 ((lim _ h).le.trans (yb' _ h).1)) r) G.1
    have C' : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) ((↑X0:Set O) ∪ (d+·) '' I)
      (fun z=>if z<d then z else h z) := 
      min1_pad_cover p D M (fun z hz=>(Finset.mem_filter.mp hz).2)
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
      have R := (S _ _ (yb' _ (YV y hy)).1 (yb' _ (YV y hy)).2
        (sep 0 (Finset.mem_insert_self _ _) _ (YV y hy)) (lim _ (YV y hy))).2
        (side _ (YV y hy))
      rwa [e y (le_self_add.trans (yb y hy).1)] at R

end LogicUnity.CrossRepo.RelativeMinShift

#print axioms LogicUnity.CrossRepo.RelativeMinShift.rel2_eq_of_min1
#print axioms LogicUnity.CrossRepo.RelativeMinShift.no_rel2_across_min1
#print axioms LogicUnity.CrossRepo.RelativeMinShift.min1_pad_cover
#print axioms LogicUnity.CrossRepo.RelativeMinShift.min1_tail_pull_iff
