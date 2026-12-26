-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadFreeExtCover; 334 of 396 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadFreeExtLaws

/-! # RoadFreeExtCover

32 of the 32 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadFree:
`Cov`, `map_ev`, `ins_cov`, `ins_r1_old`, `ins_r2_old`, `ins_r1_new`, `ins_r2_new`, `ins_rea`, `ins_mark`,
`tmpl`, `mem_tmpl1`, `mem_tmpl2`, `mem_tmplx`, `tmpl_par`, `tmpl_rea`, `tmpl_clo`, `tmpl_r1`, `Bel`, `Cop`,
`Cof` and 12 more.
-/

namespace LogicUnity.CrossRepo.RoadFree

open Set

variable {A B C : Type*} [LinearOrder A] [LinearOrder B] [LinearOrder C]

/-- f keeps order and relations -/
structure Cov (K : Str B) (S : Str A) (f : B → A) : Prop where
  mono : ∀ x ∈ K.E, ∀ y ∈ K.E, x < y → f x < f y
  mem : ∀ x ∈ K.E, f x ∈ S.E
  r1 : ∀ {x l}, K.R1 x l → S.R1 (f x) (l.map f)
  r2 : ∀ {x y}, K.R2 x y → S.R2 (f x) (f y)

theorem map_ev {n : ℕ} {f : B → C} {φ : A → B} {w : Fin n → B} {ψ : A → C} {g : Fin n → C}
    {t : List (A ⊕ₗ Fin n)} (h1 : ∀ x, il x ∈ t → f (φ x) = ψ x) (h2 : ∀ i, f (w i) = g i) :
    (t.map (ev φ w)).map f = t.map (ev ψ g) := by
  rw [List.map_map]
  refine List.map_congr_left fun z hz => ?_
  induction z using Lex.rec with | _ z =>
  rcases z with x | i
  · exact h1 x hz
  · exact h2 i

theorem ins_cov {K : Str B} {d : B} {P : Tm B} {μ : Finset (Fin P.n)} {w : Fin P.n → B}
    {S : Str A} {f : B → A} {g : Fin P.n → A} (hS : Laws S) (hP : Clo K P)
    (hF : Fit K d P μ) (hw : Pos K d w) (hK : Laws K) (hf : Cov K S f) (hg : Rea S P f g)
    (hlt : ∀ i, g i < f d) (hgt : ∀ e ∈ K.E, e < d → ∀ i, f e < g i)
    (hμ : ∀ i ∈ μ, S.R1 (g i) [f d]) :
    ∃ f', Cov (ins K d P μ w) S f' ∧ (∀ x ∈ K.E, f' x = f x) ∧ ∀ i, f' (w i) = g i := by
  classical
  let f' : B → A := fun x => if h : ∃ i, w i = x then g h.choose else f x
  have h1 : ∀ x ∈ K.E, f' x = f x := by
    intro x hx
    have : ¬ ∃ i, w i = x := by rintro ⟨i, rfl⟩; exact hw.nmem i hx
    simp only [f', dif_neg this]
  have h2 : ∀ i, f' (w i) = g i := by
    intro i
    have h : ∃ j, w j = w i := ⟨i, rfl⟩
    simp only [f', dif_pos h]
    rw [hw.mono.injective h.choose_spec]
  have hmono : ∀ x ∈ (ins K d P μ w).E, ∀ y ∈ (ins K d P μ w).E, x < y → f' x < f' y := by
    rintro x (hx | ⟨i, rfl⟩) y (hy | ⟨j, rfl⟩) h
    · rw [h1 x hx, h1 y hy]; exact hf.mono x hx y hy h
    · rw [h1 x hx, h2]; exact hgt x hx (h.trans (hw.lt j)) j
    · rw [h1 y hy, h2]
      rcases (hw.ge hy h.le).lt_or_eq with h' | rfl
      · exact (hlt i).trans (hf.mono d hF.hd y hy h')
      · exact hlt i
    · rw [h2, h2]; exact hg.mono (hw.mono.lt_iff_lt.1 h)
  have hmem : ∀ x ∈ (ins K d P μ w).E, f' x ∈ S.E := by
    rintro x (hx | ⟨i, rfl⟩)
    · rw [h1 x hx]; exact hf.mem x hx
    · rw [h2]; exact hg.mem i
  have hsub : ∀ t, Pt K.E t → Pt (ins K d P μ w).E t := fun t ht => ht.mono subset_union_left
  have hle : ∀ {l t}, Pt (ins K d P μ w).E l → Pt K.E t → l ≤ t → l.map f' ≤ t.map f := by
    intro l t hl ht h
    have : t.map f = t.map f' := List.map_congr_left fun e he => (h1 e (ht.1 e he)).symm
    rw [this]
    exact map_le_on hmono hl.1 (hsub t ht).1 h
  refine ⟨f', ⟨hmono, hmem, ?_, ?_⟩, h1, h2⟩
  · rintro x l ⟨hl, hx, h⟩
    have hx' : x ∈ (ins K d P μ w).E := by
      rcases h with h | ⟨i, rfl, -⟩
      exacts [Or.inl h.1, Or.inr ⟨i, rfl⟩]
    have hlS := hl.map hmono hmem
    have hxS : [f' x] < l.map f' :=
      map_lt_on (l := [x]) hmono (by simpa using hx') hl.1 hx
    have hdE : Pt K.E [d] := pt_single.2 hF.hd
    rcases h with ⟨h, t, h3, h4⟩ | ⟨i, rfl, ⟨t, h3, h4⟩ | ⟨h, h4 | ⟨t, h3, h4⟩⟩⟩
    · rw [h1 x h] at hxS ⊢
      exact hS.btw (hf.r1 h3) hlS hxS (hle hl (hK.s1 h3).2.1 h4)
    · rw [h2] at hxS ⊢
      refine hS.btw (hg.r1 i t h3) hlS hxS ?_
      rw [← map_ev (f := f') (φ := id) (w := w) (ψ := f)
        (fun x hx => h1 x (hP.par x (Or.inr ⟨i, t, h3, hx⟩))) h2]
      refine map_le_on hmono hl.1 ?_ h4
      intro e he
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
      induction z using Lex.rec with | _ z =>
      rcases z with x | j
      · exact Or.inl (hP.par x (Or.inr ⟨i, t, h3, hz⟩))
      · exact Or.inr ⟨j, rfl⟩
    · rw [h2] at hxS ⊢
      exact hS.btw (hμ i h) hlS hxS (hle hl hdE h4)
    · rw [h2] at hxS ⊢
      exact hS.btw (hS.tr1 (hμ i h) (hf.r1 h3)) hlS hxS (hle hl (hK.s1 h3).2.1 h4)
  · rintro x y (h | ⟨i, rfl, x', h, h'⟩ | ⟨i, j, rfl, rfl, h⟩)
    · rw [h1 x (hK.s2 h).1, h1 y (hK.s2 h).2.1]; exact hf.r2 h
    · rw [h2]
      rcases h with rfl | h
      · rw [h1 x' (hK.s2 (hF.f6 h')).1]; exact hg.rx _ _ h'
      · rw [h1 x (hK.s2 h).1]; exact hS.tr2 (hf.r2 h) (hg.rx _ _ h')
    · rw [h2, h2]; exact hg.r2 i j h

/-! ## The insertion does not change the old part, and is continuous -/

section old

variable {K : Str A} {d : A} {P : Tm A} {μ : Finset (Fin P.n)} {w : Fin P.n → A}

theorem ins_r1_old (hK : Laws K) (hw : Pos K d w) {x l} (hx : x ∈ K.E) (hl : Pt K.E l) :
    (ins K d P μ w).R1 x l ↔ K.R1 x l := by
  constructor
  · rintro ⟨-, h2, ⟨-, t, h3, h4⟩ | ⟨i, rfl, -⟩⟩
    · exact hK.btw h3 hl h2 h4
    · exact absurd hx (hw.nmem i)
  · intro h
    exact ⟨hl.mono subset_union_left, (hK.s1 h).2.2, Or.inl ⟨hx, l, h, le_rfl⟩⟩

theorem ins_r2_old (hw : Pos K d w) {x y} (hy : y ∈ K.E) :
    (ins K d P μ w).R2 x y ↔ K.R2 x y := by
  constructor
  · rintro (h | ⟨i, rfl, -⟩ | ⟨i, j, -, rfl, -⟩)
    · exact h
    · exact absurd hy (hw.nmem i)
    · exact absurd hy (hw.nmem j)
  · exact Or.inl

theorem ins_r1_new (hK : Laws K) (hF : Fit K d P μ) (hw : Pos K d w) {x i} (hx : x ∈ K.E) :
    (ins K d P μ w).R1 x [w i] ↔ x < d ∧ K.R1 x [d] := by
  constructor
  · rintro ⟨-, h2, ⟨-, t, h3, h4⟩ | ⟨j, rfl, -⟩⟩
    · have hxd : x < d := (single_lt_single.1 h2).trans (hw.lt i)
      refine ⟨hxd, hK.btw h3 (pt_single.2 hF.hd) (single_lt_single.2 hxd) ?_⟩
      obtain ⟨a, s, rfl, h1⟩ := single_le.1 h4
      exact single_le_cons.2 (hw.ge ((hK.s1 h3).2.1.1 a (by simp)) h1)
    · exact absurd hx (hw.nmem j)
  · rintro ⟨h1, h2⟩
    exact ⟨pt_single.2 (Or.inr ⟨i, rfl⟩), single_lt_single.2 (hw.gt x hx h1 i),
      Or.inl ⟨hx, _, h2, single_le_single.2 (hw.lt i).le⟩⟩

theorem ins_r2_new (hK : Laws K) (hF : Fit K d P μ) (hw : Pos K d w) {x i} (hx : x ∈ K.E) :
    (ins K d P μ w).R2 x (w i) ↔ Via K P x i := by
  constructor
  · rintro (h | ⟨j, h1, h⟩ | ⟨j, k, rfl, -, -⟩)
    · exact absurd (hK.s2 h).2.1 (hw.nmem i)
    · cases hw.mono.injective h1; exact h
    · exact absurd hx (hw.nmem j)
  · exact fun h => Or.inr (Or.inl ⟨i, rfl, h⟩)

/-- the inserted points realize the template -/
theorem ins_rea (hP : Clo K P) (hF : Fit K d P μ) (hw : Pos K d w) :
    Rea (ins K d P μ w) P id w where
  mono := hw.mono
  mem i := Or.inr ⟨i, rfl⟩
  r1 i t h := by
    refine ⟨⟨?_, ?_⟩, map_lt_on (l := [ir i]) (evw_mono hP hF hw) (ov_ir i) (ov_par h)
      (hP.c1 h).2, Or.inr ⟨i, rfl, Or.inl ⟨t, h, le_rfl⟩⟩⟩
    · intro e he
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
      induction z using Lex.rec with | _ z =>
      rcases z with x | j
      · exact Or.inl (hP.par x (Or.inr ⟨i, t, h, hz⟩))
      · exact Or.inr ⟨j, rfl⟩
    · rw [List.pairwise_map]
      refine (hP.c1 h).1.imp_of_mem fun {a b} ha hb hab => ?_
      rcases (show b ≤ a from hab).lt_or_eq with h' | h'
      · exact (evw_mono hP hF hw b (ov_par h b hb) a (ov_par h a ha) h').le
      · rw [h']
  r2 i j h := Or.inr (Or.inr ⟨i, j, rfl, rfl, h⟩)
  rx x i h := Or.inr (Or.inl ⟨i, rfl, x, Or.inl rfl, h⟩)

theorem ins_mark (hF : Fit K d P μ) (hw : Pos K d w) {i} (hi : i ∈ μ) :
    (ins K d P μ w).R1 (w i) [d] :=
  ⟨pt_single.2 (Or.inl hF.hd), single_lt_single.2 (hw.lt i),
    Or.inr ⟨i, rfl, Or.inr ⟨hi, Or.inl le_rfl⟩⟩⟩

end old

/-! ## The template of a finite set of points -/

open Classical in
/-- all relations of the points g over the parameters F, with targets in T -/
noncomputable def tmpl (K : Str A) {n : ℕ} (g : Fin n → A) (T : Finset (List (A ⊕ₗ Fin n)))
    (F : Finset A) : Tm A where
  n := n
  P1 := (Finset.univ ×ˢ (T ∪ Finset.univ.image fun j => [ir j])).filter fun p =>
    (∀ x, il x ∈ p.2 → x ∈ F) ∧ K.R1 (g p.1) (p.2.map (ev id g))
  P2 := Finset.univ.filter fun p => K.R2 (g p.1) (g p.2)
  Px := (F ×ˢ Finset.univ).filter fun p => K.R2 p.1 (g p.2)

section tmpl

variable {K : Str A} {n : ℕ} {g : Fin n → A} {T : Finset (List (A ⊕ₗ Fin n))} {F : Finset A}

theorem mem_tmpl1 {i : Fin n} {t} : (i, t) ∈ (tmpl K g T F).P1 ↔
    (t ∈ T ∨ ∃ j, t = [ir j]) ∧ (∀ x, il x ∈ t → x ∈ F) ∧ K.R1 (g i) (t.map (ev id g)) := by
  classical
  refine Finset.mem_filter.trans (and_congr_left' ?_)
  refine Finset.mem_product.trans ((and_iff_right (Finset.mem_univ _)).trans ?_)
  refine Finset.mem_union.trans (or_congr_right (Finset.mem_image.trans ?_))
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, Finset.mem_univ _, h.symm⟩⟩

theorem mem_tmpl2 {i j : Fin n} : (i, j) ∈ (tmpl K g T F).P2 ↔ K.R2 (g i) (g j) := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem mem_tmplx {x} {i : Fin n} : (x, i) ∈ (tmpl K g T F).Px ↔ x ∈ F ∧ K.R2 x (g i) := by
  classical
  exact Finset.mem_filter.trans (and_congr_left' (Finset.mem_product.trans
    (and_iff_left (Finset.mem_univ _))))

theorem tmpl_par {x} (h : (tmpl K g T F).Par x) : x ∈ F := by
  rcases h with ⟨i, h⟩ | ⟨i, t, h, h'⟩
  · exact (mem_tmplx.1 h).1
  · exact (mem_tmpl1.1 h).2.1 x h'

theorem tmpl_rea (hg : StrictMono g) (hm : ∀ i, g i ∈ K.E) : Rea K (tmpl K g T F) id g where
  mono := hg
  mem := hm
  r1 _ _ h := (mem_tmpl1.1 h).2.2
  r2 _ _ h := mem_tmpl2.1 h
  rx _ _ h := (mem_tmplx.1 h).2

theorem tmpl_clo {K' : Str A} (hK : Laws K) (hg : StrictMono g) (hm : ∀ i, g i ∈ K.E)
    (hF : ∀ x ∈ F, ∀ i, x < g i) (hF' : ∀ x ∈ F, x ∈ K'.E) : Clo K' (tmpl K g T F) := by
  have hev : ∀ x ∈ Ov (n := n) {x | x ∈ F}, ∀ y ∈ Ov (n := n) {x | x ∈ F}, x < y →
      ev id g x < ev id g y := ev_mono hg (fun _ _ _ _ h => h) hF
  have hov : ∀ {i t}, (i, t) ∈ (tmpl K g T F).P1 → ∀ e ∈ t, e ∈ Ov (n := n) {x | x ∈ F} := by
    rintro i t h e he x rfl
    exact (mem_tmpl1.1 h).2.1 x he
  have hle : ∀ {i j t}, (i, t) ∈ (tmpl K g T F).P1 → ([ir j] ≤ t ↔ [g j] ≤ t.map (ev id g)) :=
    fun {i j t} h => (map_le_iff (l := [ir j]) hev (ov_ir j) (hov h)).symm
  have hsing : ∀ {i j}, K.R1 (g i) [g j] → (i, [ir j]) ∈ (tmpl K g T F).P1 := by
    intro i j h
    refine mem_tmpl1.2 ⟨Or.inr ⟨j, rfl⟩, ?_, h⟩
    intro x hx
    exact ov_ir (X := {x | x ∈ F}) j _ hx x rfl
  refine ⟨fun x h => hF' x (tmpl_par h), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t h
    have h' := hK.s1 (mem_tmpl1.1 h).2.2
    constructor
    · have := h'.2.1.2
      rw [List.pairwise_map] at this
      refine this.imp_of_mem fun {a b} ha hb hab => ?_
      by_contra hc
      exact absurd (hev a (hov h a ha) b (hov h b hb) (not_le.1 hc)) (not_lt.2 hab)
    · exact (map_lt_iff (l := [ir i]) hev (ov_ir i) (hov h)).1 h'.2.2
  · intro i j t t' h h' hij hjt
    have h1 := (mem_tmpl1.1 h).2.2
    have h2 := mem_tmpl1.1 h'
    refine ⟨t', mem_tmpl1.2 ⟨h2.1, h2.2.1, ?_⟩, le_rfl⟩
    exact hK.tr1 (hK.btw h1 (pt_single.2 (hm j)) (single_lt_single.2 (hg hij))
      ((hle h).1 hjt)) h2.2.2
  · intro i j h
    have h1 := mem_tmpl2.1 h
    exact ⟨hg.lt_iff_lt.1 (hK.s2 h1).2.2, _, hsing (hK.sub h1), le_rfl⟩
  · intro i j k h h'
    exact mem_tmpl2.2 (hK.tr2 (mem_tmpl2.1 h) (mem_tmpl2.1 h'))
  · intro i j k t h hij hjk ht hkt
    refine mem_tmpl2.2 (hK.mix (mem_tmpl2.1 h) ?_ (hg hij))
    exact hK.btw (mem_tmpl1.1 ht).2.2 (pt_single.2 (hm k)) (single_lt_single.2 (hg hjk))
      ((hle ht).1 hkt)
  · intro x i j h h'
    have h1 := mem_tmplx.1 h
    exact ⟨x, Or.inl rfl, mem_tmplx.2 ⟨h1.1, hK.tr2 h1.2 (mem_tmpl2.1 h')⟩⟩
  · intro x i j t h hij ht hjt
    have h1 := mem_tmplx.1 h
    refine ⟨x, Or.inl rfl, mem_tmplx.2 ⟨h1.1, hK.mix h1.2 ?_ (hF x h1.1 i)⟩⟩
    exact hK.btw (mem_tmpl1.1 ht).2.2 (pt_single.2 (hm j)) (single_lt_single.2 (hg hij))
      ((hle ht).1 hjt)

theorem tmpl_r1 (hK : Laws K) (hg : StrictMono g) (hm : ∀ i, g i ∈ K.E)
    (hF : ∀ x ∈ F, ∀ i, x < g i) {i j : Fin n} {t} (h : (i, t) ∈ (tmpl K g T F).P1) (hij : i < j)
    (hjt : [ir j] ≤ t) : K.R1 (g i) [g j] := by
  have h1 := mem_tmpl1.1 h
  refine hK.btw h1.2.2 (pt_single.2 (hm j)) (single_lt_single.2 (hg hij)) ?_
  refine map_le_on (l := [ir j]) (f := ev id g) (s := Ov {x | x ∈ F})
    (ev_mono hg (fun _ _ _ _ h => h) hF) (ov_ir j) ?_ hjt
  rintro e he x rfl
  exact h1.2.1 x he

end tmpl

/-! ## Reflection (Carlson 5.3) -/

/-- H is a finite set of indecomposables below a -/
def Bel (K : Str A) (a : A) (H : Finset A) : Prop := ∀ h ∈ H, h ∈ K.E ∧ h < a

/-- g is a copy of P below a and above H -/
def Cop (K : Str A) (P : Tm A) (a : A) (H : Finset A) (g : Fin P.n → A) : Prop :=
  Rea K P id g ∧ ∀ i, g i < a ∧ ∀ h ∈ H, h < g i

/-- P has copies cofinally below a -/
def Cof (K : Str A) (P : Tm A) (a : A) : Prop := ∀ H, Bel K a H → ∃ g, Cop K P a H g

/-- finite sets in [a, b) have copies cofinally below a -/
def Ref1 (K : Str A) (a : A) (b : List A) : Prop :=
  ∀ P : Tm A, (∀ x, P.Par x → x < a) → ∀ g, Rea K P id g → (∀ i, a ≤ g i ∧ [g i] < b) →
    (∀ i t, (i, t) ∈ P.P1 → t.map (ev id g) < b) → Cof K P a

/-- the same, and points related (1) to b go to points related (1) to a -/
def Ref2 (K : Str A) (a b : A) : Prop :=
  ∀ P : Tm A, (∀ x, P.Par x → x < a) → ∀ g, Rea K P id g → (∀ i, a ≤ g i ∧ g i < b) →
    ∀ H, Bel K a H → ∃ g', Cop K P a H g' ∧ ∀ i, K.R1 (g i) [b] → K.R1 (g' i) [a]

/-- patterns with copies cofinally below a have copies cofinally below b -/
def Up (K : Str A) (a b : A) : Prop :=
  ∀ P : Tm A, (∀ x, P.Par x → x < a) → Cof K P a → Cof K P b

/-- relation 2 reflects -/
def Refl2 (K : Str A) (a b : A) : Prop := Ref2 K a b ∧ Up K a b

/-- renaming of parameters -/
def Tm.map (P : Tm A) (f : A → B) : Tm B where
  n := P.n
  P1 := by classical exact P.P1.image fun p => (p.1, p.2.map (ev (fun x => il (f x)) ir))
  P2 := P.P2
  Px := by classical exact P.Px.image fun p => (f p.1, p.2)

theorem mem_map1 {P : Tm A} {f : A → B} {i : Fin P.n} {t} : (i, t) ∈ (P.map f).P1 ↔
    ∃ s, (i, s) ∈ P.P1 ∧ t = s.map (ev (fun x => il (f x)) ir) := by
  classical
  refine Finset.mem_image.trans ?_
  constructor
  · rintro ⟨⟨j, s⟩, h, h'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact ⟨s, h, rfl⟩
  · rintro ⟨s, h, rfl⟩; exact ⟨(i, s), h, rfl⟩

theorem mem_mapx {P : Tm A} {f : A → B} {i : Fin P.n} {y} : (y, i) ∈ (P.map f).Px ↔
    ∃ x, (x, i) ∈ P.Px ∧ y = f x := by
  classical
  refine Finset.mem_image.trans ?_
  constructor
  · rintro ⟨⟨x, j⟩, h, h'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact ⟨x, h, rfl⟩
  · rintro ⟨x, h, rfl⟩; exact ⟨(x, i), h, rfl⟩

theorem map_par {P : Tm A} {f : A → B} {y} : (P.map f).Par y ↔ ∃ x, P.Par x ∧ y = f x := by
  constructor
  · rintro (⟨i, h⟩ | ⟨i, t, h, h'⟩)
    · obtain ⟨x, h2, rfl⟩ := mem_mapx.1 h
      exact ⟨x, Or.inl ⟨i, h2⟩, rfl⟩
    · obtain ⟨s, h2, rfl⟩ := mem_map1.1 h
      obtain ⟨z, hz, h1⟩ := List.mem_map.1 h'
      induction z using Lex.rec with | _ z =>
      rcases z with x | j
      · refine ⟨x, Or.inr ⟨i, s, h2, hz⟩, ?_⟩
        have h1 : (il (f x) : B ⊕ₗ Fin P.n) = il y := h1
        simpa using h1.symm
      · have h1 : (ir j : B ⊕ₗ Fin P.n) = il y := h1
        simp at h1
  · rintro ⟨x, ⟨i, h⟩ | ⟨i, t, h, h'⟩, rfl⟩
    · exact Or.inl ⟨i, mem_mapx.2 ⟨x, h, rfl⟩⟩
    · exact Or.inr ⟨i, _, mem_map1.2 ⟨t, h, rfl⟩, List.mem_map.2 ⟨il x, h', rfl⟩⟩

theorem ev_ev {n : ℕ} (φ : B → C) (g : Fin n → C) (f : A → B) (t : List (A ⊕ₗ Fin n)) :
    (t.map (ev (fun x => il (f x)) ir)).map (ev φ g) = t.map (ev (φ ∘ f) g) :=
  map_ev (fun _ _ => rfl) fun _ => rfl

theorem rea_map {S : Str C} {P : Tm A} {f : A → B} {φ : B → C} {g : Fin P.n → C} :
    Rea S (P.map f) φ g ↔ Rea S P (φ ∘ f) g := by
  constructor
  · intro h
    refine ⟨h.mono, h.mem, fun i t ht => ?_, h.r2, fun x i hx => h.rx _ _ (mem_mapx.2 ⟨x, hx, rfl⟩)⟩
    rw [← ev_ev]
    exact h.r1 i _ (mem_map1.2 ⟨t, ht, rfl⟩)
  · intro h
    refine ⟨h.mono, h.mem, fun i t ht => ?_, h.r2, fun y i hx => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := mem_map1.1 ht
      have := h.r1 i s hs
      rw [← ev_ev] at this
      exact this
    · obtain ⟨x, hx', rfl⟩ := mem_mapx.1 hx
      exact h.rx x i hx'

theorem rea_congr {S : Str C} {P : Tm A} {φ ψ : A → C} {g : Fin P.n → C}
    (h : ∀ x, P.Par x → φ x = ψ x) (hg : Rea S P φ g) : Rea S P ψ g := by
  refine ⟨hg.mono, hg.mem, fun i t ht => ?_, hg.r2, fun x i hx => ?_⟩
  · have : t.map (ev ψ g) = t.map (ev φ g) := by
      refine List.map_congr_left fun z hz => ?_
      induction z using Lex.rec with | _ z =>
      rcases z with x | j
      · exact (h x (Or.inr ⟨i, t, ht, hz⟩)).symm
      · rfl
    rw [this]; exact hg.r1 i t ht
  · rw [← h x (Or.inl ⟨i, hx⟩)]; exact hg.rx x i hx

/-- a covering carries a realization along -/
theorem rea_cov {K : Str B} {S : Str C} {f : B → C} (hf : Cov K S f) {P : Tm A} {φ : A → B}
    {g : Fin P.n → B} (hg : Rea K P φ g) : Rea S P (f ∘ φ) (f ∘ g) where
  mono i j h := hf.mono _ (hg.mem i) _ (hg.mem j) (hg.mono h)
  mem i := hf.mem _ (hg.mem i)
  r1 i t h := by
    have := hf.r1 (hg.r1 i t h)
    rwa [map_ev (φ := φ) (w := g) (ψ := f ∘ φ) (g := f ∘ g) (fun _ _ => rfl) fun _ => rfl] at this
  r2 i j h := hf.r2 (hg.r2 i j h)
  rx x i h := hf.r2 (hg.rx x i h)

end LogicUnity.CrossRepo.RoadFree
