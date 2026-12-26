-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadCoreTwoPlainSeq; 345 of 409 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadFreeExtMove

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Sequences of insertions, with arbitrary names for the new points

`Sq s`: each stage of `s` is the one before, or arises from it by an insertion that the rules allow (`Nx`). The places of the new points are arbitrary, and no list of tasks is fixed.
`sq_cov`: if `S` satisfies the laws and its relations reflect, a covering of the first stage in `S` extends to the union of all stages.
-/

namespace LogicUnity.CoreTwo

open Set LogicUnity.CrossRepo.RoadFree

set_option autoImplicit false

variable {A B : Type*} [LinearOrder A] [LinearOrder B]

/-- A stage: the structure, and the sets of points of the stages so far. -/
structure Sg (A : Type*) where
  K : Str A
  old : Set (Set A)

/-- What rule `up₂` needs of an earlier set `M`. -/
def Hs (K : Str A) (M : Set A) : Prop := M ⊆ K.E ∧ ∀ a ∈ M, ∀ q ∈ K.E, q < a → (∀ z ∈ M, z < a → z < q) →
  ∀ x ∈ M, (K.R1 x [q] → K.R1 x [a]) ∧ (K.R2 x q → K.R2 x a)

open Classical in
/-- The three rules, for templates. -/
inductive Mv (s : Sg A) : A → (P : Tm A) → Finset (Fin P.n) → Prop
  | d1 (a : A) (b : List A) (n : ℕ) (g : Fin n → A) (T : Finset (List (A ⊕ₗ Fin n))) (F : Finset A) (hab : s.K.R1 a b) (hg : StrictMono g)
      (hgb : ∀ i, g i ∈ s.K.E ∧ a ≤ g i ∧ [g i] < b) (hT : ∀ i t, (i, t) ∈ (tmpl s.K g T F).P1 → t.map (ev id g) < b)
      (hF : ∀ x ∈ F, x ∈ s.K.E ∧ x < a) : Mv s a (tmpl s.K g T F) ∅
  | d2 (a b : A) (n : ℕ) (g : Fin n → A) (T : Finset (List (A ⊕ₗ Fin n))) (F : Finset A) (hab : s.K.R2 a b) (hg : StrictMono g)
      (hgb : ∀ i, g i ∈ s.K.E ∧ a ≤ g i ∧ g i < b) (hF : ∀ x ∈ F, x ∈ s.K.E ∧ x < a)
      (hB : ∀ x i, s.K.R2 x a → s.K.R2 x (g i) → ∃ x' ∈ F, (x' = x ∨ s.K.R2 x x') ∧ s.K.R2 x' (g i)) :
      Mv s a (tmpl s.K g T F) ((Finset.univ : Finset (Fin n)).filter fun i => s.K.R1 (g i) [b])
  | u (M : Set A) (a b : A) (n : ℕ) (g : Fin n → A) (T : Finset (List (A ⊕ₗ Fin n))) (F : Finset A) (hM : M ∈ s.old) (ha : a ∈ M)
      (hab : s.K.R2 a b) (hg : StrictMono g) (hgb : ∀ i, g i ∈ s.K.E ∧ g i < a ∧ ∀ z ∈ M, z < a → z < g i)
      (hF : ∀ x ∈ F, x ∈ M ∧ x < a) : Mv s b (tmpl s.K g T F) ∅

/-- `s'` arises from `s` by an insertion. -/
structure Nx (s s' : Sg A) (d : A) (P : Tm A) (μ : Finset (Fin P.n)) (w : Fin P.n → A) : Prop where
  mv : Mv s d P μ
  pos : Pos s.K d w
  eq : s'.K = ins s.K d P μ w
  old : s'.old = insert s'.K.E s.old

/-- A sequence of stages. -/
structure Sq (s : ℕ → Sg A) : Prop where
  laws : Laws (s 0).K
  fin : (s 0).K.E.Finite
  old : (s 0).old = {(s 0).K.E}
  nx : ∀ n, s (n + 1) = s n ∨ ∃ d P μ w, Nx (s n) (s (n + 1)) d P μ w

/-- What holds at each stage. -/
structure Oks (s : Sg A) : Prop where
  laws : Laws s.K
  fin : s.K.E.Finite
  his : ∀ M ∈ s.old, Hs s.K M

theorem hs_self (K : Str A) : Hs K K.E := ⟨subset_rfl, fun _ _ q hq hqa h => absurd (h q hq hqa) (lt_irrefl _)⟩

theorem hs_ins {K : Str A} {d : A} {P : Tm A} {μ : Finset (Fin P.n)} {w : Fin P.n → A} {M : Set A} (hK : Laws K) (hF : Fit K d P μ) (hw : Pos K d w)
    (hM : Hs K M) : Hs (ins K d P μ w) M := by
  refine ⟨hM.1.trans subset_union_left, ?_⟩
  intro a ha q hq hqa hgap x hxM
  have haE := hM.1 ha
  have hxE := hM.1 hxM
  rcases hq with hqE | ⟨i, rfl⟩
  · rw [ins_r1_old hK hw hxE (pt_single.2 hqE), ins_r1_old hK hw hxE (pt_single.2 haE), ins_r2_old hw hqE, ins_r2_old hw haE]
    exact hM.2 a ha q hqE hqa hgap x hxM
  · have hda : d ≤ a := by
      by_contra h'
      exact absurd hqa (not_lt.2 (hw.gt a haE (not_le.1 h') i).le)
    have hkey : (K.R1 x [d] → K.R1 x [a]) ∧ (K.R2 x d → K.R2 x a) := by
      rcases hda.eq_or_lt with rfl | hda
      · exact ⟨id, id⟩
      · exact hM.2 a ha d hF.hd hda (fun z hz hza => (hgap z hz hza).trans (hw.lt i)) x hxM
    rw [ins_r1_old hK hw hxE (pt_single.2 haE), ins_r2_old hw haE]
    have e1 := ins_r1_new hK hF hw (i := i) hxE
    have e2 := ins_r2_new hK hF hw (i := i) hxE
    exact ⟨fun h1 => hkey.1 (e1.1 h1).2, fun h1 => hkey.2 ((e2.1 h1).dd hK hF)⟩

section step

variable {s s' : Sg A} {d : A} {P : Tm A} {μ : Finset (Fin P.n)} {w : Fin P.n → A}

theorem mv_ok (hs : Oks s) (h : Mv s d P μ) : Clo s.K P ∧ Fit s.K d P μ := by
  classical
  have hK := hs.laws
  cases h with
  | d1 _ b n g T F hab hg hgb hT hF =>
    have hFg : ∀ x ∈ F, ∀ i, x < g i := fun x hx i => (hF x hx).2.trans_le (hgb i).2.1
    refine ⟨tmpl_clo hK hg (fun i => (hgb i).1) hFg fun x hx => (hF x hx).1,
      (hK.s1 hab).1, fun x hx => (hF x (tmpl_par hx)).2, ?_, by simp, by simp, by simp⟩
    intro x i hx
    obtain ⟨h1, h2⟩ := mem_tmplx.1 hx
    rcases (hgb i).2.1.eq_or_lt with h3 | h3
    · rw [h3]; exact h2
    · exact hK.mix h2 (hK.btw hab (pt_single.2 (hgb i).1) (single_lt_single.2 h3) (hgb i).2.2.le) (hF x h1).2
  | d2 _ b n g T F hab hg hgb hF hB =>
    have hFg : ∀ x ∈ F, ∀ i, x < g i := fun x hx i => (hF x hx).2.trans_le (hgb i).2.1
    refine ⟨tmpl_clo hK hg (fun i => (hgb i).1) hFg fun x hx => (hF x hx).1,
      (hK.s2 hab).1, fun x hx => (hF x (tmpl_par hx)).2, ?_, ?_, ?_, ?_⟩
    · intro x i hx
      obtain ⟨h1, h2⟩ := mem_tmplx.1 hx
      rcases (hgb i).2.1.eq_or_lt with h3 | h3
      · rw [h3]; exact h2
      · exact hK.mix h2 (hK.btw (hK.sub hab) (pt_single.2 (hgb i).1) (single_lt_single.2 h3) (single_lt_single.2 (hgb i).2.2).le) (hF x h1).2
    · intro i j t hi hij ht hit
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      exact hK.tr1 (tmpl_r1 hK hg (fun i => (hgb i).1) hFg ht hij hit) (Finset.mem_filter.1 hi).2
    · intro i x hi hx
      have h1 : s.K.R2 x (g i) := hK.mix (hK.tr2 hx hab) (Finset.mem_filter.1 hi).2 ((hK.s2 hx).2.2.trans_le (hgb i).2.1)
      obtain ⟨x', h2, h3, h4⟩ := hB x i hx h1
      exact ⟨x', h3, mem_tmplx.2 ⟨h2, h4⟩⟩
    · intro i j k hik hij hjk hj
      refine mem_tmpl2.2 (hK.mix (mem_tmpl2.1 hik) ?_ (hg hij))
      exact hK.btw (Finset.mem_filter.1 hj).2 (pt_single.2 (hgb k).1) (single_lt_single.2 (hg hjk)) (single_lt_single.2 (hgb k).2.2).le
  | u M a _ n g T F hM ha hab hg hgb hF =>
    have hFg : ∀ x ∈ F, ∀ i, x < g i := fun x hx i => (hgb i).2.2 x (hF x hx).1 (hF x hx).2
    have hFE : ∀ x ∈ F, x ∈ s.K.E := fun x hx => (hs.his M hM).1 (hF x hx).1
    refine ⟨tmpl_clo hK hg (fun i => (hgb i).1) hFg hFE,
      (hK.s2 hab).2.1, fun x hx => (hF x (tmpl_par hx)).2.trans (hK.s2 hab).2.2, ?_, by simp, by simp, by simp⟩
    intro x i hx
    obtain ⟨h1, h2⟩ := mem_tmplx.1 hx
    exact hK.tr2 (((hs.his M hM).2 a ha (g i) (hgb i).1 (hgb i).2.1 (hgb i).2.2 x (hF x h1).1).2 h2) hab

theorem nx_ok (hs : Oks s) (h : Nx s s' d P μ w) : Oks s' := by
  obtain ⟨hP, hF⟩ := mv_ok hs h.mv
  refine ⟨h.eq ▸ ins_laws hs.laws hP hF h.pos, ?_, ?_⟩
  · rw [h.eq]; exact hs.fin.union (finite_range w)
  · intro M hM
    rw [h.old] at hM
    rcases hM with rfl | hM
    · exact hs_self _
    · rw [h.eq]; exact hs_ins hs.laws hF h.pos (hs.his M hM)

/-- What an insertion does to the old part. -/
theorem nx_mono (hs : Oks s) (h : Nx s s' d P μ w) : s.K.E ⊆ s'.K.E ∧ (∀ x ∈ s.K.E, ∀ l, Pt s.K.E l → (s'.K.R1 x l ↔ s.K.R1 x l)) ∧
    ∀ x, ∀ y ∈ s.K.E, (s'.K.R2 x y ↔ s.K.R2 x y) := by
  rw [h.eq]
  exact ⟨subset_union_left, fun x hx l hl => ins_r1_old hs.laws h.pos hx hl, fun x y hy => ins_r2_old h.pos hy⟩

end step

section seq

variable {s : ℕ → Sg A} (hq : Sq s)

include hq

theorem sq_ok : ∀ n, Oks (s n)
  | 0 => ⟨hq.laws, hq.fin, fun M hM => by rw [hq.old] at hM; rw [hM]; exact hs_self _⟩
  | n + 1 => by
    rcases hq.nx n with h | ⟨d, P, μ, w, h⟩
    · rw [h]; exact sq_ok n
    · exact nx_ok (sq_ok n) h

theorem sq_mono {m n : ℕ} (h : m ≤ n) : (s m).K.E ⊆ (s n).K.E ∧ (∀ x ∈ (s m).K.E, ∀ l, Pt (s m).K.E l → ((s n).K.R1 x l ↔ (s m).K.R1 x l)) ∧
    ∀ x, ∀ y ∈ (s m).K.E, ((s n).K.R2 x y ↔ (s m).K.R2 x y) := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨subset_rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  | succ n _ ih =>
    rcases hq.nx n with h | ⟨d, P, μ, w, h⟩
    · rw [h]; exact ih
    · obtain ⟨h1, h2, h3⟩ := nx_mono (sq_ok hq n) h
      exact ⟨ih.1.trans h1, fun x hx l hl => (h2 x (ih.1 hx) l (hl.mono ih.1)).trans (ih.2.1 x hx l hl), fun x y hy => (h3 x y (ih.1 hy)).trans (ih.2.2 x y hy)⟩

theorem sq_old : ∀ n, ∀ M ∈ (s n).old, ∃ m ≤ n, M = (s m).K.E
  | 0 => fun M hM => ⟨0, le_rfl, by rw [hq.old] at hM; exact hM⟩
  | n + 1 => fun M hM => by
    rcases hq.nx n with h | ⟨d, P, μ, w, h⟩
    · rw [h] at hM
      obtain ⟨m, hm, e⟩ := sq_old n M hM
      exact ⟨m, hm.trans n.le_succ, e⟩
    · rw [h.old] at hM
      rcases hM with rfl | hM
      · exact ⟨n + 1, le_rfl, rfl⟩
      · obtain ⟨m, hm, e⟩ := sq_old n M hM
        exact ⟨m, hm.trans n.le_succ, e⟩

theorem sq_old_mem {m n : ℕ} (h : m ≤ n) : (s m).K.E ∈ (s n).old := by
  have self : ∀ m, (s m).K.E ∈ (s m).old := by
    intro m
    induction m with
    | zero => rw [hq.old]; exact rfl
    | succ m ih =>
      rcases hq.nx m with h | ⟨d, P, μ, w, h⟩
      · rw [h]; exact ih
      · rw [h.old]; exact Or.inl rfl
  induction n, h using Nat.le_induction with
  | base => exact self m
  | succ n _ ih =>
    rcases hq.nx n with h | ⟨d, P, μ, w, h⟩
    · rw [h]; exact ih
    · rw [h.old]; exact Or.inr ih

end seq

/-- The union of the stages. -/
def un (s : ℕ → Sg A) : Str A where
  E := {x | ∃ n, x ∈ (s n).K.E}
  R1 x l := ∃ n, (s n).K.R1 x l
  R2 x y := ∃ n, (s n).K.R2 x y
  G := ∅

/-! ## Coverings -/

/-- `S` satisfies the laws, and its relations reflect. -/
structure Rfl (S : Str B) : Prop where
  laws : Laws S
  ref1 : ∀ {a b}, S.R1 a b → Ref1 S a b
  ref2 : ∀ {a b}, S.R2 a b → Refl2 S a b

section cover

variable {S : Str B} (hS : Rfl S)

include hS

theorem mv_val {s : Sg A} {f : A → B} (hs : Oks s) (hc : Cov s.K S f)
    (hV : ∀ M ∈ s.old, ∀ a ∈ M, ∀ H, Bel S (f a) H → ∃ f', Cov s.K S f' ∧ (∀ x ∈ M, f' x = f x) ∧
      ∀ q ∈ s.K.E, q < a → (∀ z ∈ M, z < a → z < q) → ∀ h ∈ H, h < f' q)
    {d P μ} (h : Mv s d P μ) {H : Finset B} (hH : Bel S (f d) H) :
    ∃ g : Fin P.n → B, Rea S P f g ∧ (∀ i, g i < f d ∧ ∀ h ∈ H, h < g i) ∧ ∀ i ∈ μ, S.R1 (g i) [f d] := by
  classical
  have hK := hs.laws
  cases h with
  | d1 _ b n g T F hab hg hgb hT hF =>
    have had := (hK.s1 hab).1
    have hreal := rea_cov hc (tmpl_rea (K := s.K) (T := T) (F := F) hg fun i => (hgb i).1)
    obtain ⟨g', h1, h2⟩ := hS.ref1 (hc.r1 hab) ((tmpl s.K g T F).map f) (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := map_par.1 hy
        exact hc.mono x (hF x (tmpl_par hx)).1 _ had (hF x (tmpl_par hx)).2)
      (fun i => f (g i)) (rea_map.2 hreal) (by
        intro i
        refine ⟨?_, map_lt_on (l := [g i]) hc.mono (by simpa using (hgb i).1) (hK.s1 hab).2.1.1 (hgb i).2.2⟩
        rcases (hgb i).2.1.eq_or_lt with h3 | h3
        · rw [h3]
        · exact (hc.mono _ had _ (hgb i).1 h3).le) (by
        intro i t ht
        obtain ⟨r, hr, rfl⟩ := mem_map1.1 ht
        have h1 := hT i r hr
        have h2 := map_lt_on hc.mono (hK.s1 (mem_tmpl1.1 hr).2.2).2.1.1 (hK.s1 hab).2.1.1 h1
        rw [map_ev (φ := id) (w := g) (ψ := f) (g := fun i => f (g i)) (fun _ _ => rfl) fun _ => rfl] at h2
        exact (ev_ev id (fun i => f (g i)) f r).trans_lt h2) H hH
    exact ⟨g', (rea_map (φ := id) (f := f)).1 h1, h2, by simp⟩
  | d2 _ b n g T F hab hg hgb hF hB =>
    have had := (hK.s2 hab).1
    have hbE := (hK.s2 hab).2.1
    have hreal := rea_cov hc (tmpl_rea (K := s.K) (T := T) (F := F) hg fun i => (hgb i).1)
    obtain ⟨g', ⟨h1, h2⟩, h3⟩ := (hS.ref2 (hc.r2 hab)).1 ((tmpl s.K g T F).map f) (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := map_par.1 hy
        exact hc.mono x (hF x (tmpl_par hx)).1 _ had (hF x (tmpl_par hx)).2)
      (fun i => f (g i)) (rea_map.2 hreal) (by
        intro i
        refine ⟨?_, hc.mono _ (hgb i).1 _ hbE (hgb i).2.2⟩
        rcases (hgb i).2.1.eq_or_lt with h3 | h3
        · rw [h3]
        · exact (hc.mono _ had _ (hgb i).1 h3).le) H hH
    exact ⟨g', (rea_map (φ := id) (f := f)).1 h1, h2, fun i hi => h3 i (hc.r1 (Finset.mem_filter.1 hi).2)⟩
  | u M a _ n g T F hM ha hab hg hgb hF =>
    have haE := (hK.s2 hab).1
    have hME := (hs.his M hM).1
    obtain ⟨g', h1, h2⟩ := (hS.ref2 (hc.r2 hab)).2 ((tmpl s.K g T F).map f) (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := map_par.1 hy
        exact hc.mono x (hME (hF x (tmpl_par hx)).1) _ haE (hF x (tmpl_par hx)).2) (by
        intro H' hH'
        obtain ⟨f', h1, h2, h3⟩ := hV M hM a ha H' hH'
        have h4 : Rea S (tmpl s.K g T F) f fun i => f' (g i) :=
          rea_congr (φ := f') (fun x hx => h2 x (hF x (tmpl_par hx)).1) (rea_cov h1 (tmpl_rea (K := s.K) (T := T) (F := F) hg fun i => (hgb i).1))
        refine ⟨fun i => f' (g i), rea_map.2 h4, fun i => ⟨?_, ?_⟩⟩
        · rw [← h2 a ha]
          exact h1.mono _ (hgb i).1 _ haE (hgb i).2.1
        · exact h3 (g i) (hgb i).1 (hgb i).2.1 (hgb i).2.2) H hH
    exact ⟨g', (rea_map (φ := id) (f := f)).1 h1, h2, by simp⟩

/-- One step. -/
theorem nx_val {s s' : Sg A} {f : A → B} (hs : Oks s) (hc : Cov s.K S f)
    (hV : ∀ M ∈ s.old, ∀ a ∈ M, ∀ H, Bel S (f a) H → ∃ f', Cov s.K S f' ∧ (∀ x ∈ M, f' x = f x) ∧
      ∀ q ∈ s.K.E, q < a → (∀ z ∈ M, z < a → z < q) → ∀ h ∈ H, h < f' q)
    {d P μ w} (h : Nx s s' d P μ w) {H : Finset B} (hH : Bel S (f d) H) :
    ∃ f', Cov s'.K S f' ∧ (∀ x ∈ s.K.E, f' x = f x) ∧ d ∈ s.K.E ∧
      ∀ q ∈ s'.K.E, q ∉ s.K.E → q < d ∧ (∀ z ∈ s.K.E, z < d → z < q) ∧ ∀ h ∈ H, h < f' q := by
  classical
  obtain ⟨hP, hF⟩ := mv_ok hs h.mv
  have hw := h.pos
  let H' : Finset B := H ∪ (hs.fin.toFinset.filter (· < d)).image f
  have hH' : Bel S (f d) H' := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hH x hx
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      have h1 := hs.fin.mem_toFinset.1 h1
      exact ⟨hc.mem _ h1, hc.mono _ h1 _ hF.hd h2⟩
  obtain ⟨g, hg1, hg2, hg3⟩ := mv_val hS hs hc hV h.mv hH'
  have hgt : ∀ e ∈ s.K.E, e < d → ∀ i, f e < g i := fun e he hed i => (hg2 i).2 _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨hs.fin.mem_toFinset.2 he, hed⟩, rfl⟩))
  obtain ⟨f', h1, h2, h3⟩ := ins_cov hS.laws hP hF hw hs.laws hc hg1 (fun i => (hg2 i).1) hgt hg3
  refine ⟨f', h.eq ▸ h1, h2, hF.hd, ?_⟩
  intro q hq hq'
  rw [h.eq] at hq
  rcases hq with hq | ⟨i, rfl⟩
  · exact absurd hq hq'
  · exact ⟨hw.lt i, fun z hz hzd => hw.gt z hz hzd i, fun h hh => by rw [h3 i]; exact (hg2 i).2 h (Finset.mem_union_left _ hh)⟩

variable {s : ℕ → Sg A} (hq : Sq s)

include hq

omit hS in
theorem cov_down {m n : ℕ} (h : m ≤ n) {f : A → B} (hf : Cov (s n).K S f) : Cov (s m).K S f := by
  obtain ⟨h1, h2, h3⟩ := sq_mono hq h
  have hL := (sq_ok hq m).laws
  exact ⟨fun x hx y hy hxy => hf.mono x (h1 hx) y (h1 hy) hxy, fun x hx => hf.mem x (h1 hx),
    fun h => hf.r1 ((h2 _ (hL.s1 h).1 _ (hL.s1 h).2.1).2 h), fun h => hf.r2 ((h3 _ _ (hL.s2 h).2.1).2 h)⟩

/-- A covering of stage m extends to stage n; the points put directly below a go above any given finite set below the image of a. -/
theorem sq_val : ∀ n, ∀ m ≤ n, ∀ f : A → B, Cov (s m).K S f → ∀ a ∈ (s m).K.E, ∀ H, Bel S (f a) H →
    ∃ f', Cov (s n).K S f' ∧ (∀ x ∈ (s m).K.E, f' x = f x) ∧ ∀ q ∈ (s n).K.E, q < a → (∀ z ∈ (s m).K.E, z < a → z < q) → ∀ h ∈ H, h < f' q := by
  classical
  have hself : ∀ n, ∀ f : A → B, Cov (s n).K S f → ∀ a ∈ (s n).K.E, ∀ H, Bel S (f a) H →
    ∃ f', Cov (s n).K S f' ∧ (∀ x ∈ (s n).K.E, f' x = f x) ∧ ∀ q ∈ (s n).K.E, q < a → (∀ z ∈ (s n).K.E, z < a → z < q) → ∀ h ∈ H, h < f' q :=
    fun n f hf a _ H _ => ⟨f, hf, fun _ _ => rfl, fun q hq hqa h => absurd (h q hq hqa) (lt_irrefl _)⟩
  intro n
  induction n with
  | zero => intro m hm; rw [Nat.le_zero.1 hm]; exact hself 0
  | succ n ih =>
    intro m hm
    rcases hm.eq_or_lt with rfl | hm
    · exact hself _
    have hm := Nat.lt_succ_iff.1 hm
    intro f hf a ha H hH
    obtain ⟨f1, h1, h2, h3⟩ := ih m hm f hf a ha H hH
    rcases hq.nx n with hn | ⟨d, P, μ, w, hn⟩
    · rw [hn]; exact ⟨f1, h1, h2, h3⟩
    have hs := sq_ok hq n
    have hmn := (sq_mono hq hm).1
    have hV : ∀ M ∈ (s n).old, ∀ a ∈ M, ∀ H, Bel S (f1 a) H → ∃ f', Cov (s n).K S f' ∧ (∀ x ∈ M, f' x = f1 x) ∧
        ∀ q ∈ (s n).K.E, q < a → (∀ z ∈ M, z < a → z < q) → ∀ h ∈ H, h < f' q := by
      intro M hM a ha H hH
      obtain ⟨m, hm, rfl⟩ := sq_old hq n M hM
      exact ih m hm f1 (cov_down hq hm h1) a ha H hH
    by_cases hB : Bel S (f1 d) H
    · obtain ⟨f', h4, h5, -, h6⟩ := nx_val hS hs h1 hV hn hB
      refine ⟨f', h4, fun x hx => (h5 x (hmn hx)).trans (h2 x hx), ?_⟩
      intro q hq hqa hgap h hh
      by_cases hq' : q ∈ (s n).K.E
      · rw [h5 _ hq']; exact h3 q hq' hqa hgap h hh
      · exact (h6 q hq hq').2.2 h hh
    · obtain ⟨f', h4, h5, h9, h6⟩ := nx_val hS hs h1 hV hn (H := ∅) (by simp [Bel])
      refine ⟨f', h4, fun x hx => (h5 x (hmn hx)).trans (h2 x hx), ?_⟩
      intro q hq hqa hgap h hh
      by_cases hq' : q ∈ (s n).K.E
      · rw [h5 _ hq']; exact h3 q hq' hqa hgap h hh
      · exfalso
        obtain ⟨h7, h8, -⟩ := h6 q hq hq'
        refine hB fun x hx => ⟨(hH x hx).1, ?_⟩
        have hda : d ≤ a := by
          by_contra hc
          exact absurd (h8 a (hmn ha) (not_le.1 hc)) (not_lt.2 hqa.le)
        rcases hda.eq_or_lt with hda | hda
        · rw [hda, h2 _ ha]; exact (hH x hx).2
        · exact h3 _ h9 hda (fun z hz hza => (hgap z hz hza).trans h7) x hx

/-- **A covering of the first stage extends to the union of all stages.** -/
theorem sq_cov {f : A → B} (hf : Cov (s 0).K S f) : ∃ f', Cov (un s) S f' ∧ ∀ x ∈ (s 0).K.E, f' x = f x := by
  classical
  have hstep : ∀ n f, Cov (s n).K S f → ∃ f', Cov (s (n + 1)).K S f' ∧ ∀ x ∈ (s n).K.E, f' x = f x := by
    intro n f hf
    rcases hq.nx n with hn | ⟨d, P, μ, w, hn⟩
    · rw [hn]; exact ⟨f, hf, fun _ _ => rfl⟩
    obtain ⟨f', h4, h5, -⟩ := nx_val hS (sq_ok hq n) hf (fun M hM a ha H hH => by
      obtain ⟨m, hm, rfl⟩ := sq_old hq n M hM
      exact sq_val hS hq n m hm f (cov_down hq hm hf) a ha H hH) hn (H := ∅) (by simp [Bel])
    exact ⟨f', h4, h5⟩
  choose! nxt hn1 hn2 using hstep
  let F : ℕ → A → B := fun n => Nat.rec f (fun n g => nxt n g) n
  have hF : ∀ n, Cov (s n).K S (F n) := by
    intro n
    induction n with
    | zero => exact hf
    | succ n ih => exact hn1 n _ ih
  have hFe : ∀ m n, m ≤ n → ∀ x ∈ (s m).K.E, F n x = F m x := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ n hmn ih => exact fun x hx => (hn2 n _ (hF n) x ((sq_mono hq hmn).1 hx)).trans (ih x hx)
  let f' : A → B := fun x => if h : ∃ n, x ∈ (s n).K.E then F (Nat.find h) x else f x
  have hf' : ∀ n, ∀ x ∈ (s n).K.E, f' x = F n x := by
    intro n x hx
    have h : ∃ n, x ∈ (s n).K.E := ⟨n, hx⟩
    simp only [f', dif_pos h]
    exact (hFe _ n (Nat.find_min' h hx) x (Nat.find_spec h)).symm
  refine ⟨f', ⟨?_, ?_, ?_, ?_⟩, hf' 0⟩
  · rintro x ⟨m, hx⟩ y ⟨n, hy⟩ hxy
    have hx := (sq_mono hq (le_max_left m n)).1 hx
    have hy := (sq_mono hq (le_max_right m n)).1 hy
    rw [hf' _ x hx, hf' _ y hy]; exact (hF _).mono x hx y hy hxy
  · rintro x ⟨m, hx⟩; rw [hf' _ x hx]; exact (hF m).mem x hx
  · rintro x l ⟨m, h⟩
    have hL := (sq_ok hq m).laws.s1 h
    rw [hf' m x hL.1, List.map_congr_left fun y hy => hf' m y (hL.2.1.1 y hy)]; exact (hF m).r1 h
  · rintro x y ⟨m, h⟩
    have hL := (sq_ok hq m).laws.s2 h
    rw [hf' m x hL.1, hf' m y hL.2.1]; exact (hF m).r2 h

end cover

end LogicUnity.CoreTwo
