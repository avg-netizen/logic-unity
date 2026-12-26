-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadFreeExtMove; 392 of 453 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadFreeExtStart

/-! # RoadFreeExtMove

26 of the 26 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadFree:
`pos`, `pos_lt`, `lt_pos`, `wp`, `Inv.pos`, `ins_inv`, `Stg`, `Move`, `Ok`, `move_ok`, `Tri`, `act`, `run`,
`run_ok`, `free`.
-/

namespace LogicUnity.CrossRepo.RoadFree

open Set

variable {A : Type*} [LinearOrder A]

/-! ## Places directly below d -/

open Classical in
/-- the greatest point of Z below d, or d - 1 -/
noncomputable def low (Z : Finset ℚ) (d : ℚ) : ℚ :=
  if h : (Z.filter (· < d)).Nonempty then (Z.filter (· < d)).max' h else d - 1

/-- n places directly below d -/
noncomputable def pos (Z : Finset ℚ) (d : ℚ) (n : ℕ) (i : Fin n) : ℚ :=
  low Z d + (d - low Z d) * (((i : ℕ) + 1 : ℚ) / (n + 1))

theorem low_lt (Z : Finset ℚ) (d : ℚ) : low Z d < d := by
  unfold low
  split_ifs with h
  · exact (Finset.mem_filter.1 (Finset.max'_mem _ h)).2
  · linarith

theorem le_low {Z : Finset ℚ} {d z : ℚ} (hz : z ∈ Z) (h : z < d) : z ≤ low Z d := by
  have h1 : z ∈ Z.filter (· < d) := Finset.mem_filter.2 ⟨hz, h⟩
  unfold low
  rw [dif_pos ⟨z, h1⟩]
  exact Finset.le_max' _ _ h1

theorem pos_mono (Z : Finset ℚ) (d : ℚ) (n : ℕ) : StrictMono (pos Z d n) := by
  intro i j h
  have h1 := low_lt Z d
  have h2 : ((i : ℕ) : ℚ) < (j : ℕ) := by exact_mod_cast h
  have h3 : (0 : ℚ) < n + 1 := by positivity
  unfold pos
  have h4 : ((i : ℕ) + 1 : ℚ) / (n + 1) < ((j : ℕ) + 1 : ℚ) / (n + 1) := by
    apply div_lt_div_of_pos_right _ h3; linarith
  have := mul_lt_mul_of_pos_left h4 (sub_pos.2 h1)
  linarith

theorem pos_lt (Z : Finset ℚ) (d : ℚ) (n : ℕ) (i : Fin n) : pos Z d n i < d := by
  have h1 := low_lt Z d
  have h3 : (0 : ℚ) < n + 1 := by positivity
  have h2 : ((i : ℕ) : ℚ) + 1 < n + 1 := by
    have : ((i : ℕ) : ℚ) < n := by exact_mod_cast i.2
    linarith
  have h4 : ((i : ℕ) + 1 : ℚ) / (n + 1) < 1 := (div_lt_one h3).2 h2
  have := mul_lt_mul_of_pos_left h4 (sub_pos.2 h1)
  unfold pos
  linarith

theorem lt_pos {Z : Finset ℚ} {d z : ℚ} (hz : z ∈ Z) (h : z < d) (n : ℕ) (i : Fin n) :
    z < pos Z d n i := by
  have h1 := low_lt Z d
  have h3 : (0 : ℚ) < n + 1 := by positivity
  have h4 : 0 < ((i : ℕ) + 1 : ℚ) / (n + 1) := by positivity
  have := mul_pos (sub_pos.2 h1) h4
  have := le_low hz h
  unfold pos
  linarith

section inv

variable {N : Str A} {K : Str (A ⊕ₗ ℚ)} {Z : Finset ℚ} {d : ℚ} {P : Tm (A ⊕ₗ ℚ)}
  {μ : Finset (Fin P.n)}

/-- the places of the new points -/
noncomputable abbrev wp (Z : Finset ℚ) (d : ℚ) (n : ℕ) (i : Fin n) : A ⊕ₗ ℚ := iq (pos Z d n i)

theorem Inv.pos (h : Inv N K Z) (d : ℚ) (n : ℕ) : Pos K (iq d) (wp Z d n) := by
  refine ⟨fun i j hij => iq_lt.2 (pos_mono Z d n hij), fun i => iq_lt.2 (pos_lt Z d n i), ?_⟩
  intro e he hd i
  rcases io_or_iq e with ⟨x, rfl⟩ | ⟨q, rfl⟩
  · exact io_lt_iq _ _
  · exact iq_lt.2 (lt_pos (h.eq.1 he) (iq_lt.1 hd) n i)

theorem le_map_up {f : A → A} {l : List A} (h : ∀ e ∈ l, e ≤ f e) : l ≤ l.map f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, ← not_lt, List.cons_lt_cons_iff]
    rintro (h1 | ⟨-, h1⟩)
    · exact absurd h1 (not_lt.2 (h a (by simp)))
    · exact absurd h1 (not_lt.2 (ih fun e he => h e (by simp [he])))

/-- each finite sum over the larger set lies below one over the smaller set -/
theorem cof_pt {A : Type*} [LinearOrder A] {K : Str A} {d : A} {n : ℕ} {w : Fin n → A}
    (hd : d ∈ K.E) (hw : Pos K d w)
    {l : List A} (hl : Pt (K.E ∪ range w) l) : ∃ t, Pt K.E t ∧ l ≤ t := by
  classical
  let u : A → A := fun e => if e ∈ K.E then e else d
  have h1 : ∀ e ∈ l, e ≤ u e := by
    intro e he
    by_cases h : e ∈ K.E
    · simp [u, h]
    · rcases hl.1 e he with h' | ⟨i, rfl⟩
      · exact absurd h' h
      · simp only [u, h, if_false]; exact (hw.lt i).le
  refine ⟨l.map u, ⟨?_, ?_⟩, le_map_up h1⟩
  · intro e he
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
    by_cases h : x ∈ K.E
    · simp only [u, h, if_true]
    · simp only [u, h, if_false]; exact hd
  · rw [List.pairwise_map]
    refine hl.2.imp_of_mem fun {a b} ha hb hab => ?_
    have hab : b ≤ a := hab
    show u b ≤ u a
    by_cases h : b ∈ K.E
    · simp only [u, h, if_true]
      exact hab.trans (h1 a ha)
    · by_cases h' : a ∈ K.E
      · simp only [u, h, h', if_true, if_false]
        rcases hl.1 b hb with h2 | ⟨i, rfl⟩
        · exact absurd h2 h
        · exact hw.ge (i := i) h' hab
      · simp only [u, h, h', if_false]; exact le_rfl

open Classical in
theorem ins_inv (h : Inv N K Z) (hP : Clo K P) (hF : Fit K (iq d) P μ) :
    Inv N (ins K (iq d) P μ (wp Z d P.n)) (Z ∪ Finset.univ.image (pos Z d P.n)) := by
  have hw := h.pos d P.n
  have hK := h.laws
  have hsub : ∀ l, Pt N.E l → Pt K.E (l.map io) := fun l hl =>
    hl.map (fun _ _ _ _ h => io_lt.2 h) fun x hx => h.eo.2 hx
  refine ⟨ins_laws hK hP hF hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.gE⟩
  · intro x
    constructor
    · rintro (h1 | ⟨i, h1⟩)
      · exact h.eo.1 h1
      · exact absurd h1.symm io_ne_iq
    · exact fun h1 => Or.inl (h.eo.2 h1)
  · intro q
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h1 | ⟨i, h1⟩)
      · exact Or.inl (h.eq.1 h1)
      · exact Or.inr ⟨i, Finset.mem_univ _, iq_inj.1 h1⟩
    · rintro (h1 | ⟨i, -, rfl⟩)
      · exact Or.inl (h.eq.2 h1)
      · exact Or.inr ⟨i, rfl⟩
  · intro x l
    constructor
    · rintro ⟨h1, h2, ⟨h3, t, h4, h5⟩ | ⟨i, h3, -⟩⟩
      · refine h.a1.1 (hK.btw h4 ⟨?_, h1.2⟩ h2 h5)
        intro e he
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
        rcases h1.1 _ he with h6 | ⟨j, h6⟩
        · exact h6
        · exact absurd h6.symm io_ne_iq
      · exact absurd h3 io_ne_iq
    · intro h1
      have h2 := h.a1.2 h1
      exact (ins_r1_old hK hw (hK.s1 h2).1 (hK.s1 h2).2.1).2 h2
  · intro x y
    constructor
    · rintro (h1 | ⟨i, h1, -⟩ | ⟨i, j, h1, -⟩)
      · exact h.a2.1 h1
      · exact absurd h1 io_ne_iq
      · exact absurd h1 io_ne_iq
    · exact fun h1 => Or.inl (h.a2.2 h1)
  · intro x l hx hl hl'
    obtain ⟨t, ht, hlt⟩ := cof_pt hF.hd hw hl
    have h1 := h.gd hx ht (hl'.trans_le hlt)
    exact ⟨hl, hl', Or.inl ⟨(hK.s1 h1).1, t, h1, hlt⟩⟩
  · rintro x q t ⟨-, -, ⟨h3, s, h4, h5⟩ | ⟨i, h3, -⟩⟩
    · obtain ⟨a, r, rfl, h6⟩ := single_le.1 ((single_le_cons.2 le_rfl).trans h5)
      rcases io_or_iq a with ⟨y, rfl⟩ | ⟨p, rfl⟩
      · exact absurd h6 (not_le.2 (io_lt_iq _ _))
      · exact h.ng h4
    · exact absurd h3 io_ne_iq
  · obtain ⟨F, hF'⟩ := h.bas
    refine ⟨F ∪ (P.Px.image Prod.fst).preimage io (fun a _ b _ h => io_inj.1 h), ?_⟩
    rintro x q (h1 | ⟨i, h1, x', h2, h3⟩ | ⟨i, j, h1, -⟩)
    · obtain ⟨b, hb, h2, h3⟩ := hF' x q h1
      exact ⟨b, Finset.mem_union_left _ hb, h2, Or.inl h3⟩
    · rw [h1]
      rcases io_or_iq x' with ⟨b, rfl⟩ | ⟨z, rfl⟩
      · refine ⟨b, Finset.mem_union_right _ (Finset.mem_preimage.2
          (Finset.mem_image.2 ⟨_, h3, rfl⟩)), ?_, Or.inr (Or.inl ⟨i, rfl, io b, Or.inl rfl, h3⟩)⟩
        exact h2.imp io_inj.1 h.a2.1
      · have h2 := h2.resolve_left io_ne_iq.symm
        obtain ⟨b, hb, h4, h5⟩ := hF' x z h2
        exact ⟨b, Finset.mem_union_left _ hb, h4,
          Or.inr (Or.inl ⟨i, rfl, iq z, Or.inr h5, h3⟩)⟩
    · exact absurd h1 io_ne_iq

/-- M is an earlier set of new points: what lies directly below a and came later has its
relations from earlier points through a. -/
def His (K : Str (A ⊕ₗ ℚ)) (Z M : Finset ℚ) : Prop :=
  M ⊆ Z ∧ ∀ a ∈ M, ∀ q ∈ Z, q < a → (∀ z ∈ M, z < a → z < q) →
    ∀ x ∈ K.E, (∀ z, x = iq z → z ∈ M) →
      (K.R1 x [iq q] → K.R1 x [iq a]) ∧ (K.R2 x (iq q) → K.R2 x (iq a))

theorem his_self : His K Z Z := by
  refine ⟨subset_rfl, fun a _ q hq hqa h => ?_⟩
  exact absurd (h q hq hqa) (lt_irrefl _)

open Classical in
theorem ins_his (h : Inv N K Z) (hF : Fit K (iq d) P μ) {M : Finset ℚ}
    (hM : His K Z M) :
    His (ins K (iq d) P μ (wp Z d P.n)) (Z ∪ Finset.univ.image (pos Z d P.n)) M := by
  have hw := h.pos d P.n
  have hK := h.laws
  refine ⟨hM.1.trans Finset.subset_union_left, ?_⟩
  intro a ha q hq hqa hgap x hx hxM
  have haE : iq a ∈ K.E := h.eq.2 (hM.1 ha)
  have hxE : x ∈ K.E := by
    rcases hx with hx | ⟨i, rfl⟩
    · exact hx
    · exact h.eq.2 (hM.1 (hxM _ rfl))
  rcases Finset.mem_union.1 hq with hq | hq
  · have hqE : iq q ∈ K.E := h.eq.2 hq
    rw [ins_r1_old hK hw hxE (pt_single.2 hqE), ins_r1_old hK hw hxE (pt_single.2 haE),
      ins_r2_old hw hqE, ins_r2_old hw haE]
    exact hM.2 a ha q hq hqa hgap x hxE hxM
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    have hda : d ≤ a := by
      by_contra h'
      have h1 := lt_pos (hM.1 ha) (not_le.1 h') P.n i
      exact absurd hqa (not_lt.2 h1.le)
    have hkey : (K.R1 x [iq d] → K.R1 x [iq a]) ∧ (K.R2 x (iq d) → K.R2 x (iq a)) := by
      rcases hda.eq_or_lt with rfl | hda
      · exact ⟨id, id⟩
      · exact hM.2 a ha d (h.eq.1 hF.hd) hda
          (fun z hz hza => (hgap z hz hza).trans (pos_lt Z d P.n i)) x hxE hxM
    rw [ins_r1_old hK hw hxE (pt_single.2 haE), ins_r2_old hw haE]
    have e1 := ins_r1_new hK hF hw (i := i) hxE
    have e2 := ins_r2_new hK hF hw (i := i) hxE
    exact ⟨fun h1 => hkey.1 (e1.1 h1).2, fun h1 => hkey.2 ((e2.1 h1).dd hK hF)⟩

end inv

/-! ## Stages and moves -/

/-- a stage: the structure, its new points, and the sets of new points of earlier stages -/
structure Stg (A : Type*) where
  K : Str (A ⊕ₗ ℚ)
  Z : Finset ℚ
  hist : Finset (Finset ℚ)

open Classical in
/-- The allowed insertions: downward reflection for 1 and for 2, upward reflection of a set that
was put below a after an earlier stage, and upward reflection from a point of N. -/
inductive Move (N : Str A) (s : Stg A) : ℚ → (P : Tm (A ⊕ₗ ℚ)) → Finset (Fin P.n) → Prop
  | d1 (a : ℚ) (b : List (A ⊕ₗ ℚ)) (n : ℕ) (g : Fin n → ℚ)
      (T : Finset (List ((A ⊕ₗ ℚ) ⊕ₗ Fin n))) (F : Finset (A ⊕ₗ ℚ))
      (hab : s.K.R1 (iq a) b) (hg : StrictMono g)
      (hgb : ∀ i, iq (g i) ∈ s.K.E ∧ a ≤ g i ∧ [iq (g i)] < b)
      (hT : ∀ i t, (i, t) ∈ (tmpl s.K (fun i => iq (g i)) T F).P1 →
        t.map (ev id fun i => iq (g i)) < b)
      (hF : ∀ x ∈ F, x ∈ s.K.E ∧ x < iq a) :
      Move N s a (tmpl s.K (fun i => iq (g i)) T F) ∅
  | d2 (a b : ℚ) (n : ℕ) (g : Fin n → ℚ)
      (T : Finset (List ((A ⊕ₗ ℚ) ⊕ₗ Fin n))) (F : Finset (A ⊕ₗ ℚ))
      (hab : s.K.R2 (iq a) (iq b)) (hg : StrictMono g)
      (hgb : ∀ i, iq (g i) ∈ s.K.E ∧ a ≤ g i ∧ g i < b)
      (hF : ∀ x ∈ F, x ∈ s.K.E ∧ x < iq a)
      (hB : ∀ x i, s.K.R2 x (iq a) → s.K.R2 x (iq (g i)) →
        ∃ x' ∈ F, (x' = x ∨ s.K.R2 x x') ∧ s.K.R2 x' (iq (g i))) :
      Move N s a (tmpl s.K (fun i => iq (g i)) T F)
        ((Finset.univ : Finset (Fin n)).filter fun i => s.K.R1 (iq (g i)) [iq b])
  | u (M : Finset ℚ) (a b : ℚ) (n : ℕ) (g : Fin n → ℚ)
      (T : Finset (List ((A ⊕ₗ ℚ) ⊕ₗ Fin n))) (F : Finset (A ⊕ₗ ℚ))
      (hM : M ∈ s.hist) (ha : a ∈ M)
      (hab : s.K.R2 (iq a) (iq b)) (hg : StrictMono g)
      (hgb : ∀ i, iq (g i) ∈ s.K.E ∧ g i < a ∧ ∀ z ∈ M, z < a → z < g i)
      (hF : ∀ x ∈ F, x ∈ s.K.E ∧ x < iq a ∧ ∀ z, x = iq z → z ∈ M) :
      Move N s b (tmpl s.K (fun i => iq (g i)) T F) ∅
  | v (c : A) (b : ℚ) (P : Tm A)
      (hc : c ∈ N.G) (hcb : s.K.R2 (io c) (iq b)) (hP : Clo N P)
      (hPc : ∀ x, P.Par x → x < c) (hco : Cof N P c) :
      Move N s b (P.map io) ∅

section move

variable {N : Str A} {s : Stg A}

theorem map_clo {K : Str (A ⊕ₗ ℚ)} {Z : Finset ℚ} (h : Inv N K Z) {P : Tm A} (hP : Clo N P) :
    Clo K (P.map io) := by
  let e : A ⊕ₗ Fin P.n → (A ⊕ₗ ℚ) ⊕ₗ Fin P.n := ev (fun x => il (io x)) ir
  have he : ∀ x ∈ (univ : Set (A ⊕ₗ Fin P.n)), ∀ y ∈ univ, x < y → e x < e y := by
    intro x _ y _ hxy
    induction x using Lex.rec with | _ x =>
    induction y using Lex.rec with | _ y =>
    rcases x with x | i <;> rcases y with y | j
    · exact Sum.Lex.inl_lt_inl_iff.2 (io_lt.2 (Sum.Lex.inl_lt_inl_iff.1 hxy))
    · exact Sum.Lex.inl_lt_inr _ _
    · exact absurd hxy Sum.Lex.not_inr_lt_inl
    · exact Sum.Lex.inr_lt_inr_iff.2 (Sum.Lex.inr_lt_inr_iff.1 hxy)
  have hle : ∀ {t t' : List (A ⊕ₗ Fin P.n)}, t.map e ≤ t'.map e ↔ t ≤ t' :=
    fun {t t'} => map_le_iff he (by simp) (by simp)
  have hlt : ∀ {t t' : List (A ⊕ₗ Fin P.n)}, t.map e < t'.map e ↔ t < t' :=
    fun {t t'} => map_lt_iff he (by simp) (by simp)
  have hV : ∀ {x i}, Via N P x i → Via K (P.map io) (io x) i := by
    rintro x i ⟨x', h1, h2⟩
    exact ⟨io x', h1.imp io_inj.2 h.a2.2, mem_mapx.2 ⟨x', h2, rfl⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := map_par.1 hy
    exact h.eo.2 (hP.par x hx)
  · intro i t ht
    obtain ⟨r, hr, rfl⟩ := mem_map1.1 ht
    have h1 := hP.c1 hr
    refine ⟨?_, (hlt (t := [ir i])).2 h1.2⟩
    have := (show Pt univ r from ⟨by simp, h1.1⟩).map (E' := univ) he (by simp)
    exact this.2
  · intro i j t t' ht ht' hij hjt
    obtain ⟨r, hr, rfl⟩ := mem_map1.1 ht
    obtain ⟨r', hr', rfl⟩ := mem_map1.1 ht'
    obtain ⟨r'', h1, h2⟩ := hP.c2 hr hr' hij ((hle (t := [ir j])).1 hjt)
    exact ⟨_, mem_map1.2 ⟨r'', h1, rfl⟩, hle.2 h2⟩
  · intro i j hij
    obtain ⟨h1, t, h2, h3⟩ := hP.c3 hij
    exact ⟨h1, _, mem_map1.2 ⟨t, h2, rfl⟩, (hle (t := [ir j])).2 h3⟩
  · exact fun h1 h2 => hP.c4 h1 h2
  · intro i j k t h1 h2 h3 ht h4
    obtain ⟨r, hr, rfl⟩ := mem_map1.1 ht
    exact hP.c5 h1 h2 h3 hr ((hle (t := [ir k])).1 h4)
  · intro y i j h1 h2
    obtain ⟨x, h3, rfl⟩ := mem_mapx.1 h1
    exact hV (hP.c7 h3 h2)
  · intro y i j t h1 h2 ht h4
    obtain ⟨x, h3, rfl⟩ := mem_mapx.1 h1
    obtain ⟨r, hr, rfl⟩ := mem_map1.1 ht
    exact hV (hP.c8 h3 h2 hr ((hle (t := [ir j])).1 h4))

/-- what holds at every stage -/
structure Ok (N : Str A) (s : Stg A) : Prop where
  inv : Inv N s.K s.Z
  his : ∀ M ∈ s.hist, His s.K s.Z M

open Classical in
theorem move_ok (hN : Gd N) (hs : Ok N s) {d P μ} (h : Move N s d P μ) :
    Clo s.K P ∧ Fit s.K (iq d) P μ := by
  have hK := hs.inv.laws
  cases h with
  | d1 _ b n g T F hab hg hgb hT hF =>
    have hg' : StrictMono fun i => iq (A := A) (g i) := fun i j h => iq_lt.2 (hg h)
    have hFg : ∀ x ∈ F, ∀ i, x < iq (g i) := fun x hx i =>
      (hF x hx).2.trans_le (by simpa using (hgb i).2.1)
    refine ⟨tmpl_clo hK hg' (fun i => (hgb i).1) hFg fun x hx => (hF x hx).1,
      (hK.s1 hab).1, fun x hx => (hF x (tmpl_par hx)).2, ?_, by simp, by simp, by simp⟩
    intro x i hx
    obtain ⟨h1, h2⟩ := mem_tmplx.1 hx
    rcases (hgb i).2.1.eq_or_lt with h3 | h3
    · rw [h3]; exact h2
    · exact hK.mix h2 (hK.btw hab (pt_single.2 (hgb i).1) (single_lt_single.2 (iq_lt.2 h3))
        (hgb i).2.2.le) (hF x h1).2
  | d2 _ b n g T F hab hg hgb hF hB =>
    have hg' : StrictMono fun i => iq (A := A) (g i) := fun i j h => iq_lt.2 (hg h)
    have hFg : ∀ x ∈ F, ∀ i, x < iq (g i) := fun x hx i =>
      (hF x hx).2.trans_le (by simpa using (hgb i).2.1)
    refine ⟨tmpl_clo hK hg' (fun i => (hgb i).1) hFg fun x hx => (hF x hx).1,
      (hK.s2 hab).1, fun x hx => (hF x (tmpl_par hx)).2, ?_, ?_, ?_, ?_⟩
    · intro x i hx
      obtain ⟨h1, h2⟩ := mem_tmplx.1 hx
      rcases (hgb i).2.1.eq_or_lt with h3 | h3
      · rw [h3]; exact h2
      · exact hK.mix h2 (hK.btw (hK.sub hab) (pt_single.2 (hgb i).1)
          (single_lt_single.2 (iq_lt.2 h3)) (single_lt_single.2 (iq_lt.2 (hgb i).2.2)).le)
          (hF x h1).2
    · intro i j t hi hij ht hit
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      exact hK.tr1 (tmpl_r1 hK hg' (fun i => (hgb i).1) hFg ht hij hit) (Finset.mem_filter.1 hi).2
    · intro i x hi hx
      have h1 : s.K.R2 x (iq (g i)) := hK.mix (hK.tr2 hx hab) (Finset.mem_filter.1 hi).2
        ((hK.s2 hx).2.2.trans_le (by simpa using (hgb i).2.1))
      obtain ⟨x', h2, h3, h4⟩ := hB x i hx h1
      exact ⟨x', h3, mem_tmplx.2 ⟨h2, h4⟩⟩
    · intro i j k hik hij hjk hj
      refine mem_tmpl2.2 (hK.mix (mem_tmpl2.1 hik) ?_ (hg' hij))
      exact hK.btw (Finset.mem_filter.1 hj).2 (pt_single.2 (hgb k).1)
        (single_lt_single.2 (hg' hjk)) (single_lt_single.2 (iq_lt.2 (hgb k).2.2)).le
  | u M a _ n g T F hM ha hab hg hgb hF =>
    have hg' : StrictMono fun i => iq (A := A) (g i) := fun i j h => iq_lt.2 (hg h)
    have hFg : ∀ x ∈ F, ∀ i, x < iq (g i) := by
      intro x hx i
      obtain ⟨h1, h2, h3⟩ := hF x hx
      rcases io_or_iq x with ⟨y, rfl⟩ | ⟨z, rfl⟩
      · exact io_lt_iq _ _
      · exact iq_lt.2 ((hgb i).2.2 z (h3 z rfl) (iq_lt.1 h2))
    refine ⟨tmpl_clo hK hg' (fun i => (hgb i).1) hFg fun x hx => (hF x hx).1,
      (hK.s2 hab).2.1, fun x hx => (hF x (tmpl_par hx)).2.1.trans (hK.s2 hab).2.2, ?_,
      by simp, by simp, by simp⟩
    intro x i hx
    obtain ⟨h1, h2⟩ := mem_tmplx.1 hx
    exact hK.tr2 (((hs.his M hM).2 a ha (g i) (hs.inv.eq.1 (hgb i).1) (hgb i).2.1 (hgb i).2.2
      x (hF x h1).1 (hF x h1).2.2).2 h2) hab
  | v c _ P hc hcb hP hPc hco =>
    refine ⟨map_clo hs.inv hP, (hK.s2 hcb).2.1, ?_, ?_, by simp, by simp, by simp⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := map_par.1 hy
      exact io_lt_iq _ _
    · intro y i hy
      obtain ⟨x, hx, rfl⟩ := mem_mapx.1 hy
      refine hK.tr2 (hs.inv.a2.2 (hN.g3 hc fun H hH => ?_)) hcb
      obtain ⟨g, h1, h2⟩ := hco H hH
      exact ⟨g i, h1.rx x i hx, h2 i⟩

/-- the data of an insertion -/
abbrev Tri (A : Type*) := ℚ × (Σ P : Tm (A ⊕ₗ ℚ), Finset (Fin P.n))

open Classical in
/-- insert, if this is an allowed move -/
noncomputable def act (N : Str A) (s : Stg A) (τ : Tri A) : Stg A :=
  if Move N s τ.1 τ.2.1 τ.2.2 then
    { K := ins s.K (iq τ.1) τ.2.1 τ.2.2 (wp s.Z τ.1 τ.2.1.n)
      Z := s.Z ∪ Finset.univ.image (pos s.Z τ.1 τ.2.1.n)
      hist := insert (s.Z ∪ Finset.univ.image (pos s.Z τ.1 τ.2.1.n)) s.hist }
  else s

open Classical in
/-- the stages of the free extension of N by Q, along the list e of data -/
noncomputable def run (N : Str A) (Q : Tm A) (e : ℕ → Tri A) : ℕ → Stg A
  | 0 => { K := st0 N Q
           Z := Finset.univ.image fun i : Fin Q.n => ((i : ℕ) : ℚ)
           hist := {Finset.univ.image fun i : Fin Q.n => ((i : ℕ) : ℚ)} }
  | n + 1 => act N (run N Q e n) (e n)

theorem act_ok (hN : Gd N) (hs : Ok N s) (τ : Tri A) : Ok N (act N s τ) := by
  unfold act
  split_ifs with h
  · obtain ⟨hP, hF⟩ := move_ok hN hs h
    refine ⟨ins_inv hs.inv hP hF, ?_⟩
    intro M hM
    rcases Finset.mem_insert.1 hM with rfl | hM
    · exact his_self
    · exact ins_his hs.inv hF (hs.his M hM)
  · exact hs

theorem run_ok (hN : Gd N) {Q : Tm A} (hQ : Sta N Q) (e : ℕ → Tri A) : ∀ n, Ok N (run N Q e n)
  | 0 => by
    refine ⟨st0_inv hN hQ, ?_⟩
    intro M hM
    rw [Finset.mem_singleton.1 hM]
    exact his_self
  | n + 1 => act_ok hN (run_ok hN hQ e n) (e n)

/-- the free extension C(Q/N): the union of the stages -/
noncomputable def free (N : Str A) (Q : Tm A) (e : ℕ → Tri A) : Str (A ⊕ₗ ℚ) where
  E := {x | ∃ n, x ∈ (run N Q e n).K.E}
  R1 x l := ∃ n, (run N Q e n).K.R1 x l
  R2 x y := ∃ n, (run N Q e n).K.R2 x y
  G := io '' N.G

end move

end LogicUnity.CrossRepo.RoadFree
