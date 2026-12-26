-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadFreeExtRefl; 426 of 482 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadFreeExtUniv

/-! # RoadFreeExtRefl

23 of the 23 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadFree:
`Fair`, `free_r2`, `stage_of`, `FInv`, `free_inv`, `rea_of_tmpl`, `par_finite`, `free_ins`, `Tm.tg`, `mem_tg`,
`par_mem`, `free_ref1`, `free_ref2`, `free_up`.
-/

namespace LogicUnity.CrossRepo.RoadFree

open Set

variable {A : Type*} [LinearOrder A]

/-- each insertion over N is tried infinitely often -/
def Fair (N : Str A) (e : ℕ → Tri A) : Prop :=
  ∀ t : Tri A, (∀ x, io x ∈ {y | t.2.1.Par y} → x ∈ N.E) → ∀ m, ∃ n ≥ m, e n = t

section union

variable {N : Str A} {Q : Tm A} {e : ℕ → Tri A}

theorem act_cons (hN : Gd N) {s : Stg A} (hs : Ok N s) (t : Tri A) :
    (∀ x ∈ s.K.E, ∀ l, Pt s.K.E l → ((act N s t).K.R1 x l ↔ s.K.R1 x l)) ∧
      ∀ x, ∀ y ∈ s.K.E, ((act N s t).K.R2 x y ↔ s.K.R2 x y) := by
  unfold act
  split_ifs with h
  · have hw := hs.inv.pos t.1 t.2.1.n
    exact ⟨fun x hx l hl => ins_r1_old hs.inv.laws hw hx hl, fun x y hy => ins_r2_old hw hy⟩
  · exact ⟨fun _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

theorem run_cons (hN : Gd N) (hQ : Sta N Q) {m n : ℕ} (h : m ≤ n) :
    (∀ x ∈ (run N Q e m).K.E, ∀ l, Pt (run N Q e m).K.E l →
      ((run N Q e n).K.R1 x l ↔ (run N Q e m).K.R1 x l)) ∧
      ∀ x, ∀ y ∈ (run N Q e m).K.E, ((run N Q e n).K.R2 x y ↔ (run N Q e m).K.R2 x y) := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨fun _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  | succ n hmn ih =>
    have h1 := act_cons hN (run_ok hN hQ e n) (e n)
    have h2 := (run_mono (e := e) hN hQ hmn).1
    exact ⟨fun x hx l hl => (h1.1 x (h2 x hx) l (hl.mono h2)).trans (ih.1 x hx l hl),
      fun x y hy => (h1.2 x y (h2 y hy)).trans (ih.2 x y hy)⟩

theorem free_r1 (hN : Gd N) (hQ : Sta N Q) {m x l} (hx : x ∈ (run N Q e m).K.E)
    (hl : Pt (run N Q e m).K.E l) : (free N Q e).R1 x l ↔ (run N Q e m).K.R1 x l := by
  constructor
  · rintro ⟨n, h⟩
    rcases le_total m n with h1 | h1
    · exact ((run_cons hN hQ h1).1 x hx l hl).1 h
    · exact (run_mono hN hQ h1).2.1 _ _ h
  · exact fun h => ⟨m, h⟩

theorem free_r2 (hN : Gd N) (hQ : Sta N Q) {m x y} (hy : y ∈ (run N Q e m).K.E) :
    (free N Q e).R2 x y ↔ (run N Q e m).K.R2 x y := by
  constructor
  · rintro ⟨n, h⟩
    rcases le_total m n with h1 | h1
    · exact ((run_cons hN hQ h1).2 x y hy).1 h
    · exact (run_mono hN hQ h1).2.2.1 _ _ h
  · exact fun h => ⟨m, h⟩

/-- finitely many points lie in one stage -/
theorem stage_of (hN : Gd N) (hQ : Sta N Q) (F : Finset (A ⊕ₗ ℚ))
    (hF : ∀ x ∈ F, x ∈ (free N Q e).E) : ∃ m, ∀ n ≥ m, ∀ x ∈ F, x ∈ (run N Q e n).K.E := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a F _ ih =>
    obtain ⟨m, hm⟩ := ih fun x hx => hF x (Finset.mem_insert_of_mem hx)
    obtain ⟨k, hk⟩ := hF a (Finset.mem_insert_self _ _)
    refine ⟨max m k, fun n hn x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact (run_mono hN hQ ((le_max_right m k).trans hn)).1 x hk
    · exact hm n ((le_max_left m k).trans hn) x hx

theorem stage_of_list (hN : Gd N) (hQ : Sta N Q) (l : List (A ⊕ₗ ℚ))
    (hl : ∀ x ∈ l, x ∈ (free N Q e).E) : ∃ m, ∀ n ≥ m, ∀ x ∈ l, x ∈ (run N Q e n).K.E := by
  classical
  obtain ⟨m, hm⟩ := stage_of hN hQ l.toFinset fun x hx => hl x (List.mem_toFinset.1 hx)
  exact ⟨m, fun n hn x hx => hm n hn x (List.mem_toFinset.2 hx)⟩

/-- what holds in the union -/
structure FInv (N : Str A) (K : Str (A ⊕ₗ ℚ)) : Prop where
  laws : Laws K
  eo : ∀ {x}, io x ∈ K.E ↔ x ∈ N.E
  a1 : ∀ {x l}, K.R1 (io x) (l.map io) ↔ N.R1 x l
  a2 : ∀ {x y}, K.R2 (io x) (io y) ↔ N.R2 x y
  gd : ∀ {x l}, x ∈ N.G → Pt K.E l → [io x] < l → K.R1 (io x) l
  ng : ∀ {x q t}, K.R1 (io x) (iq q :: t) → x ∈ N.G
  gE : K.G = io '' N.G

theorem free_inv (hN : Gd N) (hQ : Sta N Q) : FInv N (free N Q e) := by
  have hO := run_ok hN hQ e
  have hM := fun {m n} (h : m ≤ n) => run_mono (e := e) hN hQ h
  have hpt : ∀ {n l}, Pt (run N Q e n).K.E l → Pt (free N Q e).E l :=
    fun {n l} h => h.mono (E' := (free N Q e).E) fun x hx => ⟨n, hx⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · rintro x l ⟨n, h⟩
    have := (hO n).inv.laws.s1 h
    exact ⟨⟨n, this.1⟩, hpt this.2.1, this.2.2⟩
  · rintro x y ⟨n, h⟩
    have := (hO n).inv.laws.s2 h
    exact ⟨⟨n, this.1⟩, ⟨n, this.2.1⟩, this.2.2⟩
  · rintro x l t ⟨n, h⟩ hl hx hlt
    obtain ⟨m, hm⟩ := stage_of_list hN hQ l hl.1
    have h1 := (hM (le_max_right m n)).2.1 _ _ h
    exact ⟨max m n, (hO _).inv.laws.btw h1 ⟨hm _ (le_max_left m n), hl.2⟩ hx hlt⟩
  · rintro x y ⟨n, h⟩; exact ⟨n, (hO n).inv.laws.sub h⟩
  · rintro x y l ⟨m, h⟩ ⟨n, h'⟩
    exact ⟨max m n, (hO _).inv.laws.tr1 ((hM (le_max_left m n)).2.1 _ _ h)
      ((hM (le_max_right m n)).2.1 _ _ h')⟩
  · rintro x y l ⟨m, h⟩ ⟨n, h'⟩
    exact ⟨max m n, (hO _).inv.laws.tr2 ((hM (le_max_left m n)).2.2.1 _ _ h)
      ((hM (le_max_right m n)).2.2.1 _ _ h')⟩
  · rintro x y l ⟨m, h⟩ ⟨n, h'⟩ hxy
    exact ⟨max m n, (hO _).inv.laws.mix ((hM (le_max_left m n)).2.2.1 _ _ h)
      ((hM (le_max_right m n)).2.1 _ _ h') hxy⟩
  · intro x
    exact ⟨fun ⟨n, h⟩ => (hO n).inv.eo.1 h, fun h => ⟨0, (hO 0).inv.eo.2 h⟩⟩
  · intro x l
    exact ⟨fun ⟨n, h⟩ => (hO n).inv.a1.1 h, fun h => ⟨0, (hO 0).inv.a1.2 h⟩⟩
  · intro x l
    exact ⟨fun ⟨n, h⟩ => (hO n).inv.a2.1 h, fun h => ⟨0, (hO 0).inv.a2.2 h⟩⟩
  · intro x l hx hl h
    obtain ⟨m, hm⟩ := stage_of_list hN hQ l hl.1
    have h1 : Pt (run N Q e m).K.E l := ⟨hm m le_rfl, hl.2⟩
    exact ⟨m, (hO m).inv.gd hx h1 h⟩
  · rintro x q t ⟨n, h⟩; exact (hO n).inv.ng h

end union

/-! ## Templates of a set at later stages -/

section congr

variable {B : Type*} [LinearOrder B] {n : ℕ} {g : Fin n → B} {T : Finset (List (B ⊕ₗ Fin n))}
  {F : Finset B} {K K' : Str B}

theorem tmpl_congr (hK : Laws K) (hK' : Laws K') (hg : ∀ i, g i ∈ K.E) (hF : ∀ x ∈ F, x ∈ K.E)
    (h1 : ∀ x ∈ K.E, ∀ l, Pt K.E l → (K'.R1 x l ↔ K.R1 x l))
    (h2 : ∀ x, ∀ y ∈ K.E, (K'.R2 x y ↔ K.R2 x y)) : tmpl K' g T F = tmpl K g T F := by
  classical
  have h3 : ∀ p : Fin n × List (B ⊕ₗ Fin n),
      ((∀ x, il x ∈ p.2 → x ∈ F) ∧ K'.R1 (g p.1) (p.2.map (ev id g))) ↔
      ((∀ x, il x ∈ p.2 → x ∈ F) ∧ K.R1 (g p.1) (p.2.map (ev id g))) := by
    rintro ⟨i, t⟩
    refine and_congr_right fun ht => ?_
    have h4 : ∀ x ∈ t.map (ev id g), x ∈ K.E := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      induction z using Lex.rec with | _ z =>
      rcases z with x | j
      · exact hF x (ht x hz)
      · exact hg j
    constructor
    · intro h; exact (h1 _ (hg i) _ ⟨h4, (hK'.s1 h).2.1.2⟩).1 h
    · intro h; exact (h1 _ (hg i) _ (hK.s1 h).2.1).2 h
  unfold tmpl
  congr 1
  · exact Finset.filter_congr fun p _ => h3 p
  · exact Finset.filter_congr fun p _ => h2 _ _ (hg p.2)
  · exact Finset.filter_congr fun p _ => h2 _ _ (hg p.2)

/-- a template realized by g is contained in the full template of g -/
theorem rea_of_tmpl {C : Type*} [LinearOrder C] {P : Tm B} {g : Fin P.n → B}
    {T : Finset (List (B ⊕ₗ Fin P.n))} (hP : Rea K P id g) (hT : ∀ i t, (i, t) ∈ P.P1 → t ∈ T)
    (hF : ∀ x, P.Par x → x ∈ F) {S : Str C} {φ : B → C} {w : Fin P.n → C}
    (h : Rea S (tmpl K g T F) φ w) : Rea S P φ w where
  mono := h.mono
  mem := h.mem
  r1 i t ht := h.r1 i t (mem_tmpl1.2 ⟨Or.inl (hT i t ht), fun x hx => hF x (Or.inr ⟨i, t, ht, hx⟩),
    hP.r1 i t ht⟩)
  r2 i j hij := h.r2 i j (mem_tmpl2.2 (hP.r2 i j hij))
  rx x i hx := h.rx x i (mem_tmplx.2 ⟨hF x (Or.inl ⟨i, hx⟩), hP.rx x i hx⟩)

/-- the parameters of a template form a finite set -/
theorem par_finite (P : Tm B) : ∃ F : Finset B, ∀ x, x ∈ F ↔ P.Par x := by
  classical
  refine ⟨P.Px.image Prod.fst ∪ (P.P1.biUnion fun p => p.2.toFinset).preimage il
    (fun a _ b _ h => by simpa using h), fun x => ?_⟩
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_preimage, Finset.mem_biUnion]
  refine or_congr ?_ ?_
  · exact ⟨fun ⟨p, hp, h⟩ => ⟨p.2, h ▸ hp⟩, fun ⟨i, h⟩ => ⟨_, h, rfl⟩⟩
  · exact ⟨fun ⟨p, hp, h⟩ => ⟨p.1, p.2, hp, List.mem_toFinset.1 h⟩,
      fun ⟨i, t, h, h'⟩ => ⟨(i, t), h, List.mem_toFinset.2 h'⟩⟩

end congr

/-! ## Reflection for pairs of new points -/

section refl

variable {N : Str A} {Q : Tm A} {e : ℕ → Tri A}

/-- what one successful insertion gives in the union -/
theorem free_ins (hN : Gd N) (hQ : Sta N Q) {n d P μ} (he : e n = (d, ⟨P, μ⟩))
    (hm : Move N (run N Q e n) d P μ) :
    ∃ w : Fin P.n → ℚ, Rea (free N Q e) P id (fun i => iq (w i)) ∧ (∀ i, w i < d) ∧
      (∀ x ∈ (run N Q e n).K.E, x < iq d → ∀ i, x < iq (w i)) ∧
      ∀ i ∈ μ, (free N Q e).R1 (iq (w i)) [iq d] := by
  have hs := run_ok hN hQ e n
  obtain ⟨hP, hF⟩ := move_ok hN hs hm
  have hw := hs.inv.pos d P.n
  have hstage : (run N Q e (n + 1)).K = ins (run N Q e n).K (iq d) P μ
      (wp (run N Q e n).Z d P.n) := by
    change (act N (run N Q e n) (e n)).K = _
    rw [he]; unfold act; rw [if_pos hm]
  have h1 := ins_rea hP hF hw
  rw [← hstage] at h1
  refine ⟨pos (run N Q e n).Z d P.n, ⟨h1.mono, fun i => ⟨_, h1.mem i⟩, fun i t ht => ⟨_, h1.r1 i t ht⟩,
    fun i j hij => ⟨_, h1.r2 i j hij⟩, fun x i hx => ⟨_, h1.rx x i hx⟩⟩, pos_lt _ _ _, hw.gt, ?_⟩
  intro i hi
  refine ⟨n + 1, ?_⟩
  rw [hstage]
  exact ins_mark hF hw hi

theorem new_ge {a : ℚ} {x : A ⊕ₗ ℚ} (h : iq a ≤ x) : ∃ q, x = iq q := by
  rcases io_or_iq x with ⟨y, rfl⟩ | h1
  · exact absurd h (not_le.2 (io_lt_iq _ _))
  · exact h1

/-- the targets of a template -/
noncomputable def Tm.tg {B : Type*} (P : Tm B) : Finset (List (B ⊕ₗ Fin P.n)) := by
  classical exact P.P1.image Prod.snd

theorem mem_tg {B : Type*} {P : Tm B} {t} : t ∈ P.tg ↔ ∃ i, (i, t) ∈ P.P1 := by
  classical
  unfold Tm.tg
  rw [Finset.mem_image]
  exact ⟨fun ⟨p, h, h'⟩ => ⟨p.1, h' ▸ h⟩, fun ⟨i, h⟩ => ⟨_, h, rfl⟩⟩

/-- The full template of a realization, taken at a stage k where everything is there. It is the
same at later stages, and a copy of it is a copy of P. -/
theorem full_tmpl (hN : Gd N) (hQ : Sta N Q) {P : Tm (A ⊕ₗ ℚ)} {q : Fin P.n → ℚ}
    (hg : Rea (free N Q e) P id fun i => iq (q i)) {F : Finset (A ⊕ₗ ℚ)} {k : ℕ}
    (hF : ∀ x, P.Par x → x ∈ F) (hFE : ∀ x ∈ F, x ∈ (run N Q e k).K.E)
    (hqE : ∀ i, iq (q i) ∈ (run N Q e k).K.E) :
    (∀ n ≥ k, tmpl (run N Q e n).K (fun i => iq (q i)) P.tg F =
      tmpl (run N Q e k).K (fun i => iq (q i)) P.tg F) ∧
    (∀ w : Fin P.n → A ⊕ₗ ℚ, Rea (free N Q e)
      (tmpl (run N Q e k).K (fun i => iq (q i)) P.tg F) id w → Rea (free N Q e) P id w) ∧
    ∀ x, (tmpl (run N Q e k).K (fun i => iq (q i)) P.tg F).Par (io x) → x ∈ N.E := by
  have hI := free_inv (e := e) hN hQ
  refine ⟨fun n hn => tmpl_congr (run_ok hN hQ e k).inv.laws (run_ok hN hQ e n).inv.laws hqE
    hFE (run_cons hN hQ hn).1 (run_cons hN hQ hn).2, fun w h1 => ?_,
    fun x hx => (run_ok hN hQ e k).inv.eo.1 (hFE _ (tmpl_par hx))⟩
  refine rea_of_tmpl (K := (run N Q e k).K) (T := P.tg) (F := F)
    ⟨hg.mono, hqE, fun i t hit => ?_, fun i j hij => (free_r2 hN hQ (hqE j)).1 (hg.r2 i j hij),
      fun x i hx => (free_r2 hN hQ (hqE i)).1 (hg.rx x i hx)⟩
    (fun i t hit => mem_tg.2 ⟨i, hit⟩) hF h1
  have h4 := hg.r1 i t hit
  refine (free_r1 hN hQ (hqE i) ⟨?_, (hI.laws.s1 h4).2.1.2⟩).1 h4
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  induction z using Lex.rec with | _ z =>
  rcases z with x | j
  · exact hFE x (hF x (Or.inr ⟨i, t, hit, hz⟩))
  · exact hqE j

theorem par_mem {K : Str A} (hK : Laws K) {P : Tm A} {g} (hg : Rea K P id g) {x}
    (hx : P.Par x) : x ∈ K.E := by
  rcases hx with ⟨i, h⟩ | ⟨i, t, h, h'⟩
  · exact (hK.s2 (hg.rx x i h)).1
  · exact (hK.s1 (hg.r1 i t h)).2.1.1 x (List.mem_map.2 ⟨il x, h', rfl⟩)

theorem free_ref1 (hN : Gd N) (hQ : Sta N Q) (he : Fair N e) {a : ℚ} {b : List (A ⊕ₗ ℚ)}
    (hab : (free N Q e).R1 (iq a) b) : Ref1 (free N Q e) (iq a) b := by
  classical
  have hI := free_inv (e := e) hN hQ
  intro P hPa g hg hgb ht H hH
  choose q hq using fun i => new_ge (hgb i).1
  obtain rfl : g = fun i => iq (q i) := funext hq
  obtain ⟨F, hF⟩ := par_finite P
  obtain ⟨m, hm⟩ := stage_of hN hQ (F ∪ H ∪ Finset.univ.image (fun i => iq (q i)) ∪ {iq a}) (by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx
    rcases hx with ((hx | hx) | ⟨i, rfl⟩) | rfl
    exacts [par_mem hI.laws hg ((hF x).1 hx), (hH x hx).1, hg.mem i, (hI.laws.s1 hab).1])
  obtain ⟨m', hm'⟩ := stage_of_list hN hQ b (hI.laws.s1 hab).2.1.1
  let k := max m m'
  have hE : ∀ n ≥ k, (∀ x ∈ F, x ∈ (run N Q e n).K.E) ∧ (∀ x ∈ H, x ∈ (run N Q e n).K.E) ∧
      (∀ i, iq (q i) ∈ (run N Q e n).K.E) ∧ iq a ∈ (run N Q e n).K.E := by
    intro n hn
    have h := hm n ((le_max_left m m').trans hn)
    refine ⟨fun x hx => h x ?_, fun x hx => h x ?_, fun i => h _ ?_, h _ ?_⟩ <;> simp_all
  have hbE : ∀ n ≥ k, Pt (run N Q e n).K.E b := fun n hn =>
    ⟨hm' n ((le_max_right m m').trans hn), (hI.laws.s1 hab).2.1.2⟩
  obtain ⟨hf1, hf2, hf3⟩ := full_tmpl hN hQ hg (fun x hx => (hF x).2 hx) (hE k le_rfl).1
    (hE k le_rfl).2.2.1
  obtain ⟨n, hn, hen⟩ := he (a, ⟨tmpl (run N Q e k).K (fun i => iq (q i)) P.tg F, ∅⟩) hf3 k
  have hmv : Move N (run N Q e n) a (tmpl (run N Q e k).K (fun i => iq (q i)) P.tg F) ∅ := by
    rw [← hf1 n hn]
    refine Move.d1 a b P.n q P.tg F ((free_r1 hN hQ (hE n hn).2.2.2 (hbE n hn)).1 hab)
      (fun i j h => iq_lt.1 (hg.mono h)) (fun i => ⟨(hE n hn).2.2.1 i, ?_, (hgb i).2⟩) ?_
      (fun x hx => ⟨(hE n hn).1 x hx, hPa x ((hF x).1 hx)⟩)
    · simpa using (hgb i).1
    · intro i t hit
      rcases (mem_tmpl1.1 hit).1 with h | ⟨j, rfl⟩
      · obtain ⟨i', h1⟩ := mem_tg.1 h
        exact ht i' t h1
      · exact (hgb j).2
  obtain ⟨w, h1, h2, h3, -⟩ := free_ins hN hQ hen hmv
  exact ⟨fun i => iq (w i), hf2 _ h1, fun i => ⟨iq_lt.2 (h2 i), fun h hh =>
      h3 h ((hE n hn).2.1 h hh) (hH h hh).2 i⟩⟩

/-- downward reflection for relation 2; the copy consists of new points -/
theorem free_ref2_new (hN : Gd N) (hQ : Sta N Q) (he : Fair N e) {a b : ℚ}
    (hab : (free N Q e).R2 (iq a) (iq b)) (P : Tm (A ⊕ₗ ℚ)) (hPa : ∀ x, P.Par x → x < iq a)
    (q : Fin P.n → ℚ) (hg : Rea (free N Q e) P id fun i => iq (q i))
    (hgb : ∀ i, a ≤ q i ∧ q i < b) (H : Finset (A ⊕ₗ ℚ)) (hH : Bel (free N Q e) (iq a) H) :
    ∃ w : Fin P.n → ℚ, Cop (free N Q e) P (iq a) H (fun i => iq (w i)) ∧
      ∀ i, (free N Q e).R1 (iq (q i)) [iq b] → (free N Q e).R1 (iq (w i)) [iq a] := by
  classical
  have hI := free_inv (e := e) hN hQ
  obtain ⟨F, hF⟩ := par_finite P
  obtain ⟨k, hk⟩ := stage_of hN hQ
    (F ∪ H ∪ Finset.univ.image (fun i => iq (q i)) ∪ {iq a, iq b}) (by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_insert] at hx
    rcases hx with ((hx | hx) | ⟨i, rfl⟩) | rfl | rfl
    exacts [par_mem hI.laws hg ((hF x).1 hx), (hH x hx).1, hg.mem i, (hI.laws.s2 hab).1,
      (hI.laws.s2 hab).2.1])
  have hE : ∀ n ≥ k, (∀ x ∈ F, x ∈ (run N Q e n).K.E) ∧ (∀ x ∈ H, x ∈ (run N Q e n).K.E) ∧
      (∀ i, iq (q i) ∈ (run N Q e n).K.E) ∧ iq a ∈ (run N Q e n).K.E ∧
      iq b ∈ (run N Q e n).K.E := by
    intro n hn
    have h := hk n hn
    refine ⟨fun x hx => h x ?_, fun x hx => h x ?_, fun i => h _ ?_, h _ ?_, h _ ?_⟩ <;> simp_all
  have hOk := run_ok hN hQ e k
  obtain ⟨Fb, hFb⟩ := hOk.inv.bas
  let F' : Finset (A ⊕ₗ ℚ) := (F ∪ (Fb.image io ∪ (run N Q e k).Z.image iq)).filter
    fun x => x ∈ (run N Q e k).K.E ∧ x < iq a
  have hF'1 : ∀ x ∈ F', x ∈ (run N Q e k).K.E ∧ x < iq a := fun x hx => (Finset.mem_filter.1 hx).2
  have hF'2 : ∀ x, P.Par x → x ∈ F' := fun x hx => Finset.mem_filter.2
    ⟨Finset.mem_union_left _ ((hF x).2 hx), (hE k le_rfl).1 x ((hF x).2 hx), hPa x hx⟩
  have hbas : ∀ x i, (run N Q e k).K.R2 x (iq a) → (run N Q e k).K.R2 x (iq (q i)) →
      ∃ x' ∈ F', (x' = x ∨ (run N Q e k).K.R2 x x') ∧ (run N Q e k).K.R2 x' (iq (q i)) := by
    intro x i h1 h2
    have h3 := hOk.inv.laws.s2 h1
    rcases io_or_iq x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · obtain ⟨b', h4, h5, h6⟩ := hFb y _ h2
      refine ⟨io b', Finset.mem_filter.2 ⟨?_, (hOk.inv.laws.s2 h6).1, io_lt_iq _ _⟩,
        h5.imp io_inj.2 hOk.inv.a2.2, h6⟩
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h4))
    · refine ⟨iq z, Finset.mem_filter.2 ⟨?_, h3.1, h3.2.2⟩, Or.inl rfl, h2⟩
      exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (hOk.inv.eq.1 h3.1)))
  obtain ⟨hf1, hf2, hf3⟩ := full_tmpl hN hQ hg hF'2 (fun x hx => (hF'1 x hx).1)
    (hE k le_rfl).2.2.1
  let μ : Finset (Fin P.n) := Finset.univ.filter fun i => (run N Q e k).K.R1 (iq (q i)) [iq b]
  obtain ⟨n, hn, hen⟩ := he (a, ⟨tmpl (run N Q e k).K (fun i => iq (q i)) P.tg F', μ⟩) hf3 k
  have hc := run_cons (e := e) hN hQ hn
  have hμ : μ = (Finset.univ : Finset (Fin P.n)).filter fun i =>
      (run N Q e n).K.R1 (iq (q i)) [iq b] :=
    Finset.filter_congr fun i _ => (hc.1 _ ((hE k le_rfl).2.2.1 i) _
      (pt_single.2 (hE k le_rfl).2.2.2.2)).symm
  have hmv : Move N (run N Q e n) a (tmpl (run N Q e k).K (fun i => iq (q i)) P.tg F') μ := by
    have h0 := Move.d2 (N := N) (s := run N Q e n) a b P.n q P.tg F'
      ((free_r2 hN hQ (hE n hn).2.2.2.2).1 hab)
      (fun i j h => iq_lt.1 (hg.mono h)) (fun i => ⟨(hE n hn).2.2.1 i, hgb i⟩)
      (fun x hx => ⟨(run_mono hN hQ hn).1 x (hF'1 x hx).1, (hF'1 x hx).2⟩) (by
        intro x i h1 h2
        obtain ⟨x', h3, h4, h5⟩ := hbas x i ((hc.2 x _ (hE k le_rfl).2.2.2.1).1 h1)
          ((hc.2 x _ ((hE k le_rfl).2.2.1 i)).1 h2)
        exact ⟨x', h3, h4.imp id ((run_mono hN hQ hn).2.2.1 _ _),
          (run_mono hN hQ hn).2.2.1 _ _ h5⟩)
    rw [hμ]
    convert h0 using 1
    · exact (hf1 n hn).symm
    · exact HEq.rfl
  obtain ⟨w, h1, h2, h3, h4⟩ := free_ins hN hQ hen hmv
  refine ⟨w, ⟨hf2 _ h1, fun i => ⟨iq_lt.2 (h2 i), fun h hh =>
      h3 h ((hE n hn).2.1 h hh) (hH h hh).2 i⟩⟩, fun i hi => h4 i ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (free_r1 hN hQ ((hE k le_rfl).2.2.1 i)
    (pt_single.2 (hE k le_rfl).2.2.2.2)).1 hi⟩

theorem free_ref2 (hN : Gd N) (hQ : Sta N Q) (he : Fair N e) {a b : ℚ}
    (hab : (free N Q e).R2 (iq a) (iq b)) : Ref2 (free N Q e) (iq a) (iq b) := by
  intro P hPa g hg hgb H hH
  choose q hq using fun i => new_ge (hgb i).1
  obtain rfl : g = fun i => iq (q i) := funext hq
  obtain ⟨w, h1, h2⟩ := free_ref2_new hN hQ he hab P hPa q hg
    (fun i => ⟨by simpa using (hgb i).1, iq_lt.1 (hgb i).2⟩) H hH
  exact ⟨_, h1, h2⟩

/-- there is a new point below each new source of relation 2 -/
theorem new_below (hN : Gd N) (hQ : Sta N Q) (he : Fair N e) {a b : ℚ}
    (hab : (free N Q e).R2 (iq a) (iq b)) : ∃ q, iq q ∈ (free N Q e).E ∧ q < a := by
  have hI := free_inv (e := e) hN hQ
  let P : Tm (A ⊕ₗ ℚ) := ⟨1, ∅, ∅, ∅⟩
  obtain ⟨w, ⟨h1, h2⟩, -⟩ := free_ref2_new hN hQ he hab P
    (by rintro x (⟨i, h⟩ | ⟨i, t, h, -⟩) <;> simp [P] at h) (fun _ => a)
    ⟨fun i j h => by
      exact absurd h (by rw [Subsingleton.elim (α := Fin 1) i j]; exact lt_irrefl _),
      fun _ => (hI.laws.s2 hab).1, by simp [P], by simp [P], by simp [P]⟩
    (fun _ => ⟨le_rfl, iq_lt.1 (hI.laws.s2 hab).2.2⟩) ∅ (by simp [Bel])
  exact ⟨w (0 : Fin 1), h1.mem (0 : Fin 1), iq_lt.1 (h2 (0 : Fin 1)).1⟩

/-- **upward reflection for new pairs** -/
theorem free_up (hN : Gd N) (hQ : Sta N Q) (he : Fair N e) {a b : ℚ}
    (hab : (free N Q e).R2 (iq a) (iq b)) : Up (free N Q e) (iq a) (iq b) := by
  classical
  have hI := free_inv (e := e) hN hQ
  intro P hPa hco H hH
  obtain ⟨q0, hq0, hq0a⟩ := new_below hN hQ he hab
  obtain ⟨F, hF⟩ := par_finite P
  have hFE : ∀ x ∈ F, x ∈ (free N Q e).E := by
    intro x hx
    obtain ⟨g, hg, -⟩ := hco ∅ (by simp [Bel])
    exact par_mem hI.laws hg ((hF x).1 hx)
  obtain ⟨m, hm⟩ := stage_of hN hQ (F ∪ H ∪ {iq q0, iq a, iq b}) (by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx
    rcases hx with (hx | hx) | rfl | rfl | rfl
    exacts [hFE x hx, (hH x hx).1, hq0, (hI.laws.s2 hab).1, (hI.laws.s2 hab).2.1])
  have hE : ∀ n ≥ m, (∀ x ∈ F, x ∈ (run N Q e n).K.E) ∧ (∀ x ∈ H, x ∈ (run N Q e n).K.E) ∧
      iq q0 ∈ (run N Q e n).K.E ∧ iq a ∈ (run N Q e n).K.E ∧ iq b ∈ (run N Q e n).K.E := by
    intro n hn
    have h := hm n hn
    refine ⟨fun x hx => h x ?_, fun x hx => h x ?_, h _ ?_, h _ ?_, h _ ?_⟩ <;> simp_all
  have hOm := (run_ok hN hQ e m).inv
  obtain ⟨g, hg, hg2⟩ := hco (((run N Q e m).Z.filter (· < a)).image iq) (by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
    exact ⟨⟨m, hOm.eq.2 h1⟩, iq_lt.2 h2⟩)
  have hgap : ∀ i, ∀ z ∈ (run N Q e m).Z, z < a → iq z < g i := fun i z hz hza =>
    (hg2 i).2 _ (Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨hz, hza⟩, rfl⟩)
  choose q hq using fun i => new_ge (hgap i q0 (hOm.eq.1 (hE m le_rfl).2.2.1) hq0a).le
  obtain rfl : g = fun i => iq (q i) := funext hq
  obtain ⟨k', hk'⟩ := stage_of hN hQ (Finset.univ.image (fun i => iq (q i))) (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hg.mem i)
  let k := max m k'
  have hmk : m ≤ k := le_max_left _ _
  have hqE : ∀ n ≥ k, ∀ i, iq (q i) ∈ (run N Q e n).K.E := fun n hn i =>
    hk' n ((le_max_right m k').trans hn) _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨hf1, hf2, hf3⟩ := full_tmpl hN hQ hg (fun x hx => (hF x).2 hx) (hE k hmk).1
    (hqE k le_rfl)
  obtain ⟨n, hn, hen⟩ := he (b, ⟨tmpl (run N Q e k).K (fun i => iq (q i)) P.tg F, ∅⟩) hf3 k
  have hmn : m ≤ n := hmk.trans hn
  have hhist : ∀ n ≥ m, (run N Q e m).Z ∈ (run N Q e n).hist := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      cases m with
      | zero => exact Finset.mem_singleton_self _
      | succ m =>
        change (act N (run N Q e m) (e m)).Z ∈ (act N (run N Q e m) (e m)).hist
        clear * -
        unfold act
        split_ifs with h
        · exact Finset.mem_insert_self _ _
        · induction m with
          | zero => exact Finset.mem_singleton_self _
          | succ m ih =>
            change (act N (run N Q e m) (e m)).Z ∈ (act N (run N Q e m) (e m)).hist
            unfold act
            split_ifs with h'
            · exact Finset.mem_insert_self _ _
            · exact ih h'
    | succ n _ ih =>
      change _ ∈ (act N (run N Q e n) (e n)).hist
      unfold act
      split_ifs with h
      · exact Finset.mem_insert_of_mem ih
      · exact ih
  have hmv : Move N (run N Q e n) b (tmpl (run N Q e k).K (fun i => iq (q i)) P.tg F) ∅ := by
    rw [← hf1 n hn]
    refine Move.u (run N Q e m).Z a b P.n q P.tg F (hhist n hmn)
      (hOm.eq.1 (hE m le_rfl).2.2.2.1) ((free_r2 hN hQ (hE n hmn).2.2.2.2).1 hab)
      (fun i j h => iq_lt.1 (hg.mono h)) (fun i => ⟨hqE n hn i, iq_lt.1 (hg2 i).1,
        fun z hz hza => iq_lt.1 (hgap i z hz hza)⟩) ?_
    intro x hx
    refine ⟨(hE n hmn).1 x hx, hPa x ((hF x).1 hx), ?_⟩
    rintro z rfl
    exact hOm.eq.1 ((hE m le_rfl).1 _ hx)
  obtain ⟨w, h1, h2, h3, -⟩ := free_ins hN hQ hen hmv
  exact ⟨fun i => iq (w i), hf2 _ h1, fun i => ⟨iq_lt.2 (h2 i), fun h hh =>
      h3 h ((hE n hmn).2.1 h hh) (hH h hh).2 i⟩⟩

end refl

end LogicUnity.CrossRepo.RoadFree
