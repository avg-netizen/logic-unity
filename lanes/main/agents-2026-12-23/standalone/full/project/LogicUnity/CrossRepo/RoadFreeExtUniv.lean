-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadFreeExtUniv; 387 of 423 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadFreeExtMove

/-! # RoadFreeExtUniv

14 of the 14 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadFree:
`Tgt`, `Cv`, `Rea.up`, `run_mono`, `free_cov`.
-/

namespace LogicUnity.CrossRepo.RoadFree

open Set

variable {A : Type*} [LinearOrder A]

/-- S contains N as an initial part, H is a finite set separating N from the points above it, and
relations in S with targets in the initial segment D reflect. -/
structure Tgt (N S : Str A) (H : Finset A) (D : Set (List A)) : Prop where
  laws : Laws S
  low : IsLowerSet D
  sub : ∀ x ∈ N.E, x ∈ S.E
  ini : ∀ x ∈ S.E, ∀ y ∈ N.E, x < y → x ∈ N.E
  r1 : ∀ {x l}, N.R1 x l → S.R1 x l
  r2 : ∀ {x y}, N.R2 x y → S.R2 x y
  hE : ∀ h ∈ H, h ∈ S.E
  fl : ∀ y ∈ S.E, (∀ h ∈ H, h < y) → ∀ x ∈ N.E, x < y
  ref1 : ∀ {a b}, a ∉ N.E → b ∈ D → S.R1 a b → Ref1 S a b
  ref2 : ∀ {a b}, [b] ∈ D → S.R2 a b → Refl2 S a b

/-- f covers the stage s in S over N, above H and with targets in D -/
structure Cv (N S : Str A) (H : Finset A) (D : Set (List A)) (s : Stg A) (f : A ⊕ₗ ℚ → A) :
    Prop where
  cov : Cov s.K S f
  id : ∀ x ∈ N.E, f (io x) = x
  fl : ∀ q ∈ s.Z, ∀ h ∈ H, h < f (iq q)
  tz : ∀ q ∈ s.Z, [f (iq q)] ∈ D
  t1 : ∀ q l, s.K.R1 (iq q) l → l.map f ∈ D

section val

variable {N S : Str A} {H₀ : Finset A} {D : Set (List A)} {s : Stg A} {f : A ⊕ₗ ℚ → A}

theorem Cv.nmem (hS : Tgt N S H₀ D) (hs : Ok N s) (hf : Cv N S H₀ D s f) {q : ℚ} (hq : q ∈ s.Z) :
    f (iq q) ∉ N.E := fun h =>
  lt_irrefl _ (hS.fl _ (hf.cov.mem _ (hs.inv.eq.2 hq)) (hf.fl q hq) _ h)

theorem Rea.up (h1 : ∀ x ∈ N.E, x ∈ S.E) (h2 : ∀ {x l}, N.R1 x l → S.R1 x l)
    (h3 : ∀ {x y}, N.R2 x y → S.R2 x y) {B : Type*} [LinearOrder B] {P : Tm B} {φ : B → A} {g}
    (h : Rea N P φ g) : Rea S P φ g :=
  ⟨h.mono, fun i => h1 _ (h.mem i), fun i t ht => h2 (h.r1 i t ht), fun i j hij => h3 (h.r2 i j hij),
    fun x i hx => h3 (h.rx x i hx)⟩

/-- the images of the points to be inserted -/
theorem move_val (hS : Tgt N S H₀ D) (hs : Ok N s) (hf : Cv N S H₀ D s f)
    (hV : ∀ M ∈ s.hist, ∀ a ∈ M, ∀ H, Bel S (f (iq a)) H → ∃ f', Cv N S H₀ D s f' ∧
      (∀ x ∈ s.K.E, (∀ z, x = iq z → z ∈ M) → f' x = f x) ∧
      ∀ q ∈ s.Z, q < a → (∀ z ∈ M, z < a → z < q) → ∀ h ∈ H, h < f' (iq q))
    {d P μ} (h : Move N s d P μ) {H : Finset A} (hH : Bel S (f (iq d)) H) :
    ∃ g : Fin P.n → A, Rea S P f g ∧ (∀ i, g i < f (iq d) ∧ ∀ h ∈ H, h < g i) ∧
      ∀ i ∈ μ, S.R1 (g i) [f (iq d)] := by
  classical
  have hK := hs.inv.laws
  have hc := hf.cov
  cases h with
  | d1 _ b n g T F hab hg hgb hT hF =>
    have hg' : StrictMono fun i => iq (A := A) (g i) := fun i j h => iq_lt.2 (hg h)
    have had := (hK.s1 hab).1
    have hR := hS.ref1 (hf.nmem hS hs (hs.inv.eq.1 had)) (hf.t1 _ _ hab) (hc.r1 hab)
    have hreal := rea_cov hc (tmpl_rea (K := s.K) (T := T) (F := F) hg' fun i => (hgb i).1)
    obtain ⟨g', h1, h2⟩ := hR ((tmpl s.K (fun i => iq (g i)) T F).map f) (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := map_par.1 hy
        exact hc.mono x (hF x (tmpl_par hx)).1 _ had (hF x (tmpl_par hx)).2)
      (fun i => f (iq (g i))) (rea_map.2 hreal) (by
        intro i
        refine ⟨?_, map_lt_on (l := [iq (g i)]) hc.mono (by simpa using (hgb i).1)
          (hK.s1 hab).2.1.1 (hgb i).2.2⟩
        rcases (hgb i).2.1.eq_or_lt with h3 | h3
        · rw [h3]
        · exact (hc.mono _ had _ (hgb i).1 (iq_lt.2 h3)).le) (by
        intro i t ht
        obtain ⟨r, hr, rfl⟩ := mem_map1.1 ht
        have h1 := hT i r hr
        have h2 := map_lt_on hc.mono (hK.s1 (mem_tmpl1.1 hr).2.2).2.1.1 (hK.s1 hab).2.1.1 h1
        rw [map_ev (φ := id) (w := fun i => iq (g i)) (ψ := f) (g := fun i => f (iq (g i)))
          (fun _ _ => rfl) fun _ => rfl] at h2
        exact (ev_ev id (fun i => f (iq (g i))) f r).trans_lt h2) H hH
    exact ⟨g', (rea_map (φ := id) (f := f)).1 h1, h2, by simp⟩
  | d2 _ b n g T F hab hg hgb hF hB =>
    have hg' : StrictMono fun i => iq (A := A) (g i) := fun i j h => iq_lt.2 (hg h)
    have had := (hK.s2 hab).1
    have hbE := (hK.s2 hab).2.1
    have hR := (hS.ref2 (hf.tz _ (hs.inv.eq.1 hbE)) (hc.r2 hab)).1
    have hreal := rea_cov hc (tmpl_rea (K := s.K) (T := T) (F := F) hg' fun i => (hgb i).1)
    obtain ⟨g', ⟨h1, h2⟩, h3⟩ := hR ((tmpl s.K (fun i => iq (g i)) T F).map f) (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := map_par.1 hy
        exact hc.mono x (hF x (tmpl_par hx)).1 _ had (hF x (tmpl_par hx)).2)
      (fun i => f (iq (g i))) (rea_map.2 hreal) (by
        intro i
        refine ⟨?_, hc.mono _ (hgb i).1 _ hbE (iq_lt.2 (hgb i).2.2)⟩
        rcases (hgb i).2.1.eq_or_lt with h3 | h3
        · rw [h3]
        · exact (hc.mono _ had _ (hgb i).1 (iq_lt.2 h3)).le) H hH
    exact ⟨g', (rea_map (φ := id) (f := f)).1 h1, h2, fun i hi => h3 i (hc.r1 (Finset.mem_filter.1 hi).2)⟩
  | u M a _ n g T F hM ha hab hg hgb hF =>
    have hg' : StrictMono fun i => iq (A := A) (g i) := fun i j h => iq_lt.2 (hg h)
    have haE := (hK.s2 hab).1
    have hR := (hS.ref2 (hf.tz _ (hs.inv.eq.1 (hK.s2 hab).2.1)) (hc.r2 hab)).2
    obtain ⟨g', h1, h2⟩ := hR ((tmpl s.K (fun i => iq (g i)) T F).map f) (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := map_par.1 hy
        exact hc.mono x (hF x (tmpl_par hx)).1 _ haE (hF x (tmpl_par hx)).2.1) (by
        intro H' hH'
        obtain ⟨f', h1, h2, h3⟩ := hV M hM a ha H' hH'
        have h4 : Rea S (tmpl s.K (fun i => iq (g i)) T F) f fun i => f' (iq (g i)) := by
          refine rea_congr (φ := f') ?_
            (rea_cov h1.cov (tmpl_rea (K := s.K) (T := T) (F := F) hg' fun i => (hgb i).1))
          intro x hx
          have := hF x (tmpl_par hx)
          exact h2 x this.1 this.2.2
        refine ⟨fun i => f' (iq (g i)), rea_map.2 h4, fun i => ⟨?_, ?_⟩⟩
        · rw [← h2 (iq a) haE fun z hz => iq_inj.1 hz ▸ ha]
          exact h1.cov.mono _ (hgb i).1 _ haE (iq_lt.2 (hgb i).2.1)
        · exact h3 (g i) (hs.inv.eq.1 (hgb i).1) (hgb i).2.1 (hgb i).2.2) H hH
    exact ⟨g', (rea_map (φ := id) (f := f)).1 h1, h2, by simp⟩
  | v c _ P hc' hcb hP hPc hco =>
    have hcN : c ∈ N.E := hs.inv.eo.1 (hK.s2 hcb).1
    have h0 := hc.r2 hcb
    rw [hf.id c hcN] at h0
    have hR := (hS.ref2 (hf.tz _ (hs.inv.eq.1 (hK.s2 hcb).2.1)) h0).2
    obtain ⟨g', h1, h2⟩ := hR P hPc (by
      intro H' hH'
      obtain ⟨g', h1, h2⟩ := hco H' fun h hh =>
        ⟨hS.ini h (hH' h hh).1 c hcN (hH' h hh).2, (hH' h hh).2⟩
      exact ⟨g', h1.up hS.sub hS.r1 hS.r2, h2⟩) H hH
    refine ⟨g', rea_map.2 (rea_congr (φ := id) (fun x hx => ?_) h1), h2, by simp⟩
    exact (hf.id x (hP.par x hx)).symm

/-- one step -/
theorem act_val (hN : Gd N) (hS : Tgt N S H₀ D) (hs : Ok N s) (hf : Cv N S H₀ D s f)
    (hV : ∀ M ∈ s.hist, ∀ a ∈ M, ∀ H, Bel S (f (iq a)) H → ∃ f', Cv N S H₀ D s f' ∧
      (∀ x ∈ s.K.E, (∀ z, x = iq z → z ∈ M) → f' x = f x) ∧
      ∀ q ∈ s.Z, q < a → (∀ z ∈ M, z < a → z < q) → ∀ h ∈ H, h < f' (iq q))
    (t : Tri A) {H : Finset A} (hH : Bel S (f (iq t.1)) H) :
    ∃ f', Cv N S H₀ D (act N s t) f' ∧ (∀ x ∈ s.K.E, f' x = f x) ∧
      ∀ q ∈ (act N s t).Z, q ∉ s.Z → q < t.1 ∧ (∀ z ∈ s.Z, z < t.1 → z < q) ∧ t.1 ∈ s.Z ∧
        ∀ h ∈ H, h < f' (iq q) := by
  classical
  by_cases h : Move N s t.1 t.2.1 t.2.2
  swap
  · have : act N s t = s := by unfold act; rw [if_neg h]
    rw [this]
    exact ⟨f, hf, fun _ _ => rfl, fun q h1 h2 => absurd h1 h2⟩
  have hact : act N s t = { K := ins s.K (iq t.1) t.2.1 t.2.2 (wp s.Z t.1 t.2.1.n)
                            Z := s.Z ∪ Finset.univ.image (pos s.Z t.1 t.2.1.n)
                            hist := insert (s.Z ∪ Finset.univ.image (pos s.Z t.1 t.2.1.n)) s.hist } := by
    unfold act; rw [if_pos h]
  rw [hact]
  obtain ⟨hP, hF⟩ := move_ok hN hs h
  have hw := hs.inv.pos t.1 t.2.1.n
  have hK := hs.inv.laws
  have hc := hf.cov
  have hd : t.1 ∈ s.Z := hs.inv.eq.1 hF.hd
  let H' : Finset A := H ∪ H₀ ∪ (s.Z.filter (· < t.1)).image fun q => f (iq q)
  have hH' : Bel S (f (iq t.1)) H' := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact hH x hx
      · exact ⟨hS.hE x hx, hf.fl _ hd x hx⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      exact ⟨hc.mem _ (hs.inv.eq.2 h1), hc.mono _ (hs.inv.eq.2 h1) _ hF.hd (iq_lt.2 h2)⟩
  obtain ⟨g, hg1, hg2, hg3⟩ := move_val hS hs hf hV h hH'
  have hgt : ∀ e ∈ s.K.E, e < iq t.1 → ∀ i, f e < g i := by
    intro e he hed i
    rcases io_or_iq e with ⟨x, rfl⟩ | ⟨q, rfl⟩
    · have hx := hs.inv.eo.1 he
      rw [hf.id x hx]
      exact hS.fl (g i) (hg1.mem i) (fun h hh => (hg2 i).2 h
        (Finset.mem_union_left _ (Finset.mem_union_right _ hh))) x hx
    · exact (hg2 i).2 _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨q, Finset.mem_filter.2 ⟨hs.inv.eq.1 he, iq_lt.1 hed⟩, rfl⟩))
  obtain ⟨f', h1, h2, h3⟩ := ins_cov hS.laws hP hF hw hK hc hg1 (fun i => (hg2 i).1) hgt hg3
  have hdle : ∀ l, Pt (ins s.K (iq t.1) t.2.1 t.2.2 (wp s.Z t.1 t.2.1.n)).E l → l ≤ [iq t.1] →
      l.map f' ∈ D := by
    intro l hl hle
    have h4 := map_le_on (l' := [iq t.1]) h1.mono hl.1 (fun x hx => by
      rw [List.mem_singleton.1 hx]; exact Or.inl hF.hd) hle
    refine hS.low h4 ?_
    rw [List.map_cons, h2 _ hF.hd]
    exact hf.tz _ hd
  have hold : ∀ l m, Pt (ins s.K (iq t.1) t.2.1 t.2.2 (wp s.Z t.1 t.2.1.n)).E l → Pt s.K.E m →
      l ≤ m → m.map f ∈ D → l.map f' ∈ D := by
    intro l m hl hm hle h4
    have h5 := map_le_on h1.mono hl.1 (hm.mono subset_union_left).1 hle
    refine hS.low h5 ?_
    rwa [List.map_congr_left fun e he => h2 e (hm.1 e he)]
  refine ⟨f', ⟨h1, ?_, ?_, ?_, ?_⟩, h2, ?_⟩
  · intro x hx
    rw [h2 _ (hs.inv.eo.2 hx)]
    exact hf.id x hx
  · intro q hq h hh
    rcases Finset.mem_union.1 hq with hq | hq
    · rw [h2 _ (hs.inv.eq.2 hq)]; exact hf.fl q hq h hh
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
      rw [show f' (iq (pos s.Z t.1 t.2.1.n i)) = g i from h3 i]
      exact (hg2 i).2 h (Finset.mem_union_left _ (Finset.mem_union_right _ hh))
  · intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · rw [h2 _ (hs.inv.eq.2 hq)]; exact hf.tz q hq
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
      rw [show f' (iq (pos s.Z t.1 t.2.1.n i)) = g i from h3 i]
      exact hS.low (single_le_single.2 (hg2 i).1.le) (hf.tz _ hd)
  · rintro q l ⟨hl, -, ⟨h4, m, h5, h6⟩ | ⟨i, -, ⟨m, h5, h6⟩ | ⟨-, h5 | ⟨m, h5, h6⟩⟩⟩⟩
    · exact hold l m hl (hK.s1 h5).2.1 h6 (hf.t1 q m h5)
    · exact hdle l hl (h6.trans (target_lt hF hw h5).le)
    · exact hdle l hl h5
    · exact hold l m hl (hK.s1 h5).2.1 h6 (hf.t1 _ m h5)
  · intro q hq hq'
    rcases Finset.mem_union.1 hq with hq | hq
    · exact absurd hq hq'
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
      refine ⟨pos_lt _ _ _ i, fun z hz hzd => lt_pos hz hzd _ i, hd, fun h hh => ?_⟩
      rw [show f' (iq (pos s.Z t.1 t.2.1.n i)) = g i from h3 i]
      exact (hg2 i).2 h (Finset.mem_union_left _ (Finset.mem_union_left _ hh))

variable {Q : Tm A} {e : ℕ → Tri A}

/-! ## Along the stages -/

theorem act_mono (N : Str A) (s : Stg A) (t : Tri A) :
    (∀ x ∈ s.K.E, x ∈ (act N s t).K.E) ∧ (∀ x l, s.K.R1 x l → Laws s.K → (act N s t).K.R1 x l) ∧
      (∀ x y, s.K.R2 x y → (act N s t).K.R2 x y) ∧ s.Z ⊆ (act N s t).Z := by
  classical
  unfold act
  split_ifs with h
  · refine ⟨fun x hx => Or.inl hx, fun x l h1 h2 => ?_, fun x y h1 => Or.inl h1,
      Finset.subset_union_left⟩
    have := h2.s1 h1
    exact ⟨this.2.1.mono subset_union_left, this.2.2, Or.inl ⟨this.1, l, h1, le_rfl⟩⟩
  · exact ⟨fun _ h => h, fun _ _ h _ => h, fun _ _ h => h, subset_rfl⟩

theorem run_mono (hN : Gd N) (hQ : Sta N Q) {m n : ℕ} (h : m ≤ n) :
    (∀ x ∈ (run N Q e m).K.E, x ∈ (run N Q e n).K.E) ∧
      (∀ x l, (run N Q e m).K.R1 x l → (run N Q e n).K.R1 x l) ∧
      (∀ x y, (run N Q e m).K.R2 x y → (run N Q e n).K.R2 x y) ∧
      (run N Q e m).Z ⊆ (run N Q e n).Z := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨fun _ h => h, fun _ _ h => h, fun _ _ h => h, subset_rfl⟩
  | succ n _ ih =>
    have h1 := act_mono N (run N Q e n) (e n)
    exact ⟨fun x hx => h1.1 x (ih.1 x hx),
      fun x l hx => h1.2.1 x l (ih.2.1 x l hx) (run_ok hN hQ e n).inv.laws,
      fun x y hx => h1.2.2.1 x y (ih.2.2.1 x y hx), ih.2.2.2.trans h1.2.2.2⟩

theorem run_hist (N : Str A) (Q : Tm A) (e : ℕ → Tri A) : ∀ n, ∀ M ∈ (run N Q e n).hist,
    ∃ m ≤ n, M = (run N Q e m).Z
  | 0 => fun M hM => ⟨0, le_rfl, Finset.mem_singleton.1 hM⟩
  | n + 1 => by
    classical
    intro M hM
    have ih := run_hist N Q e n
    by_cases h : Move N (run N Q e n) (e n).1 (e n).2.1 (e n).2.2
    · have hM' : M ∈ insert ((run N Q e n).Z ∪
          Finset.univ.image (pos (run N Q e n).Z (e n).1 (e n).2.1.n)) (run N Q e n).hist := by
        change M ∈ (act N (run N Q e n) (e n)).hist at hM
        unfold act at hM
        rwa [if_pos h] at hM
      rcases Finset.mem_insert.1 hM' with rfl | hM'
      · refine ⟨n + 1, le_rfl, ?_⟩
        change _ = (act N (run N Q e n) (e n)).Z
        unfold act
        rw [if_pos h]
      · obtain ⟨m, hm, h1⟩ := ih M hM'
        exact ⟨m, hm.trans n.le_succ, h1⟩
    · change M ∈ (act N (run N Q e n) (e n)).hist at hM
      unfold act at hM
      rw [if_neg h] at hM
      obtain ⟨m, hm, h1⟩ := ih M hM
      exact ⟨m, hm.trans n.le_succ, h1⟩

theorem Cv.down (hN : Gd N) (hQ : Sta N Q) {m n : ℕ} (h : m ≤ n)
    (hf : Cv N S H₀ D (run N Q e n) f) : Cv N S H₀ D (run N Q e m) f := by
  obtain ⟨h1, h2, h3, h4⟩ := run_mono (e := e) hN hQ h
  exact ⟨⟨fun x hx y hy hxy => hf.cov.mono x (h1 x hx) y (h1 y hy) hxy,
    fun x hx => hf.cov.mem x (h1 x hx), fun h => hf.cov.r1 (h2 _ _ h),
    fun h => hf.cov.r2 (h3 _ _ h)⟩, hf.id, fun q hq => hf.fl q (h4 hq), fun q hq => hf.tz q (h4 hq),
    fun q l h => hf.t1 q l (h2 _ _ h)⟩

/-- a covering of stage m extends to stage n, with the points put directly below a above any
given finite set below the image of a -/
def ValAt (N S : Str A) (Q : Tm A) (e : ℕ → Tri A) (H₀ : Finset A) (D : Set (List A))
    (m n : ℕ) : Prop :=
  ∀ f, Cv N S H₀ D (run N Q e m) f → ∀ a ∈ (run N Q e m).Z, ∀ H, Bel S (f (iq a)) H →
    ∃ f', Cv N S H₀ D (run N Q e n) f' ∧ (∀ x ∈ (run N Q e m).K.E, f' x = f x) ∧
      ∀ q ∈ (run N Q e n).Z, q < a → (∀ z ∈ (run N Q e m).Z, z < a → z < q) →
        ∀ h ∈ H, h < f' (iq q)

theorem hist_of_val (hN : Gd N) (hQ : Sta N Q) {n : ℕ}
    (ih : ∀ m ≤ n, ValAt N S Q e H₀ D m n) (hf : Cv N S H₀ D (run N Q e n) f) :
    ∀ M ∈ (run N Q e n).hist, ∀ a ∈ M, ∀ H, Bel S (f (iq a)) H →
      ∃ f', Cv N S H₀ D (run N Q e n) f' ∧
      (∀ x ∈ (run N Q e n).K.E, (∀ z, x = iq z → z ∈ M) → f' x = f x) ∧
      ∀ q ∈ (run N Q e n).Z, q < a → (∀ z ∈ M, z < a → z < q) → ∀ h ∈ H, h < f' (iq q) := by
  intro M hM a ha H hH
  obtain ⟨m, hm, rfl⟩ := run_hist N Q e n M hM
  obtain ⟨f', h1, h2, h3⟩ := ih m hm f (hf.down hN hQ hm) a ha H hH
  refine ⟨f', h1, fun x hx hxM => h2 x ?_, h3⟩
  rcases io_or_iq x with ⟨y, rfl⟩ | ⟨q, rfl⟩
  · exact (run_ok hN hQ e m).inv.eo.2 ((run_ok hN hQ e n).inv.eo.1 hx)
  · exact (run_ok hN hQ e m).inv.eq.2 (hxM q rfl)

/-- every stage is cofinally valid in S -/
theorem run_val (hN : Gd N) (hS : Tgt N S H₀ D) (hQ : Sta N Q) :
    ∀ n, ∀ m ≤ n, ValAt N S Q e H₀ D m n := by
  classical
  have hself : ∀ n, ValAt N S Q e H₀ D n n := by
    intro n f hf a ha H hH
    exact ⟨f, hf, fun _ _ => rfl, fun q hq hqa h => absurd (h q hq hqa) (lt_irrefl _)⟩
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
    have hs := run_ok hN hQ e n
    have hmn := run_mono (e := e) hN hQ hm
    have haE : iq a ∈ (run N Q e m).K.E := (run_ok hN hQ e m).inv.eq.2 ha
    by_cases hB : Bel S (f1 (iq (e n).1)) H
    · obtain ⟨f', h4, h5, h6⟩ := act_val hN hS hs h1 (hist_of_val hN hQ ih h1) (e n) hB
      refine ⟨f', h4, fun x hx => (h5 x (hmn.1 x hx)).trans (h2 x hx), ?_⟩
      intro q hq hqa hgap h hh
      by_cases hq' : q ∈ (run N Q e n).Z
      · rw [h5 _ (hs.inv.eq.2 hq')]; exact h3 q hq' hqa hgap h hh
      · exact (h6 q hq hq').2.2.2 h hh
    · obtain ⟨f', h4, h5, h6⟩ := act_val hN hS hs h1 (hist_of_val hN hQ ih h1) (e n) (H := ∅)
        (by simp [Bel])
      refine ⟨f', h4, fun x hx => (h5 x (hmn.1 x hx)).trans (h2 x hx), ?_⟩
      intro q hq hqa hgap h hh
      by_cases hq' : q ∈ (run N Q e n).Z
      · rw [h5 _ (hs.inv.eq.2 hq')]; exact h3 q hq' hqa hgap h hh
      · exfalso
        obtain ⟨h7, h8, h9, -⟩ := h6 q hq hq'
        refine hB fun x hx => ⟨(hH x hx).1, ?_⟩
        have hda : (e n).1 ≤ a := by
          by_contra hc
          exact absurd (h8 a (hmn.2.2.2 ha) (not_le.1 hc)) (not_lt.2 hqa.le)
        rcases hda.eq_or_lt with hda | hda
        · rw [hda, h2 _ haE]; exact (hH x hx).2
        · exact h3 _ h9 hda (fun z hz hza => (hgap z hz hza).trans h7) x hx

/-- **Coverings of any stage extend over the whole free extension.** -/
theorem free_cov (hN : Gd N) (hS : Tgt N S H₀ D) (hQ : Sta N Q) (k : ℕ)
    (hf : Cv N S H₀ D (run N Q e k) f) :
    ∃ f', Cov (free N Q e) S f' ∧ (∀ n, Cv N S H₀ D (run N Q e n) f') ∧
      ∀ x ∈ (run N Q e k).K.E, f' x = f x := by
  classical
  have hstep : ∀ n f, Cv N S H₀ D (run N Q e n) f → ∃ f', Cv N S H₀ D (run N Q e (n + 1)) f' ∧
      ∀ x ∈ (run N Q e n).K.E, f' x = f x := by
    intro n f hf
    obtain ⟨f', h4, h5, -⟩ := act_val hN hS (run_ok hN hQ e n) hf
      (hist_of_val hN hQ (run_val hN hS hQ n) hf) (e n) (H := ∅) (by simp [Bel])
    exact ⟨f', h4, h5⟩
  choose! nxt hn1 hn2 using hstep
  let F : ℕ → A ⊕ₗ ℚ → A := fun n => Nat.rec f (fun n g => nxt (k + n) g) n
  have hF : ∀ n, Cv N S H₀ D (run N Q e (k + n)) (F n) := by
    intro n
    induction n with
    | zero => exact hf
    | succ n ih => exact hn1 (k + n) _ ih
  have hFe : ∀ m n, m ≤ n → ∀ x ∈ (run N Q e (k + m)).K.E, F n x = F m x := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ n hmn ih =>
      intro x hx
      exact (hn2 (k + n) _ (hF n) x
        ((run_mono hN hQ (Nat.add_le_add_left hmn k)).1 x hx)).trans (ih x hx)
  let f' : A ⊕ₗ ℚ → A := fun x =>
    if h : ∃ n, x ∈ (run N Q e (k + n)).K.E then F (Nat.find h) x else f x
  have hf' : ∀ n, ∀ x ∈ (run N Q e (k + n)).K.E, f' x = F n x := by
    intro n x hx
    have h : ∃ n, x ∈ (run N Q e (k + n)).K.E := ⟨n, hx⟩
    simp only [f', dif_pos h]
    exact (hFe _ n (Nat.find_min' h hx) x (Nat.find_spec h)).symm
  have hmap : ∀ n l, Pt (run N Q e (k + n)).K.E l → l.map f' = l.map (F n) := fun n l hl =>
    List.map_congr_left fun x hx => hf' n x (hl.1 x hx)
  have hcv' : ∀ n, Cv N S H₀ D (run N Q e (k + n)) f' := by
    intro n
    have ho := (run_ok hN hQ e (k + n)).inv
    have h1 := hF n
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [hf' n x hx, hf' n y hy]; exact h1.cov.mono x hx y hy hxy
    · intro x hx
      rw [hf' n x hx]; exact h1.cov.mem x hx
    · intro x l h
      rw [hf' n x (ho.laws.s1 h).1, hmap n l (ho.laws.s1 h).2.1]; exact h1.cov.r1 h
    · intro x y h
      rw [hf' n x (ho.laws.s2 h).1, hf' n y (ho.laws.s2 h).2.1]; exact h1.cov.r2 h
    · intro x hx
      rw [hf' n _ (ho.eo.2 hx)]; exact h1.id x hx
    · intro q hq
      rw [hf' n _ (ho.eq.2 hq)]; exact h1.fl q hq
    · intro q hq
      rw [hf' n _ (ho.eq.2 hq)]; exact h1.tz q hq
    · intro q l h
      rw [hmap n l (ho.laws.s1 h).2.1]; exact h1.t1 q l h
  have hcv : ∀ n, Cv N S H₀ D (run N Q e n) f' := fun n =>
    (hcv' n).down hN hQ (Nat.le_add_left n k)
  refine ⟨f', ⟨?_, ?_, ?_, ?_⟩, hcv, hf' 0⟩
  · rintro x ⟨m, hx⟩ y ⟨n, hy⟩ hxy
    exact (hcv (max m n)).cov.mono x ((run_mono hN hQ (le_max_left m n)).1 x hx) y
      ((run_mono hN hQ (le_max_right m n)).1 y hy) hxy
  · rintro x ⟨m, hx⟩; exact (hcv m).cov.mem x hx
  · rintro x l ⟨m, hx⟩; exact (hcv m).cov.r1 hx
  · rintro x y ⟨m, hx⟩; exact (hcv m).cov.r2 hx

end val

end LogicUnity.CrossRepo.RoadFree
