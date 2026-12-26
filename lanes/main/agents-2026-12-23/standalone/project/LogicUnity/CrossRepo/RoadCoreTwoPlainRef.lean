-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadCoreTwoPlainRef; 350 of 423 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadCoreTwoPlain
import LogicUnity.CrossRepo.RoadCoreTwoPlainSeq
import LogicUnity.CrossRepo.RoadFreeExtRefl

/-! (Text of the whole file in the library; not everything it names is kept here.)

# The generations of `RoadCoreTwoPlain`: the laws hold and all relations reflect

`gen_sq`: a generation is a sequence of insertions. `gen_rfl`: in its union the laws hold, and each relation <₁ and <₂ reflects.
-/

namespace LogicUnity.CoreTwo

open Set LogicUnity.CrossRepo.RoadFree

set_option autoImplicit false

/-- A plain stage as a structure. -/
def toSg (S : Stage) : Sg ℚ := ⟨⟨S.pts, S.r1, S.r2, ∅⟩, S.old⟩

theorem str_ext {A : Type*} {K K' : Str A} (h : K.E = K'.E) (h1 : ∀ x l, K.R1 x l ↔ K'.R1 x l) (h2 : ∀ x y, K.R2 x y ↔ K'.R2 x y) (h3 : K.G = K'.G) : K = K' := by
  cases K; cases K'
  obtain rfl : _ = _ := h
  obtain rfl : _ = _ := funext fun x => funext fun l => propext (h1 x l)
  obtain rfl : _ = _ := funext fun x => funext fun l => propext (h2 x l)
  obtain rfl : _ = _ := h3
  rfl

/-! ## A step is an insertion -/

section step

variable {S S' : Stage} {d : ℚ} {G F : Finset ℚ} {T : Finset (List ℚ)} {μ : Set ℚ} {c : ℚ → ℚ}

theorem allowed_below (hs : Oks (toSg S)) (h : Allowed S d G F T μ) : d ∈ S.pts ∧ ∀ x ∈ F, x < d ∧ ∀ g ∈ G, x < g := by
  cases h with
  | down₁ b h1 h2 h3 h4 => exact ⟨(hs.laws.s1 h1).1, fun x hx => ⟨h4 x hx, fun g hg => (h4 x hx).trans_le (h2 g hg).1⟩⟩
  | down₂ b h1 h2 h3 h4 => exact ⟨(hs.laws.s2 h1).1, fun x hx => ⟨h3 x hx, fun g hg => (h3 x hx).trans_le (h2 g hg).1⟩⟩
  | up₂ M a h1 h2 h3 h4 h5 =>
    exact ⟨(hs.laws.s2 h3).2.1, fun x hx => ⟨(h5 x hx).2.trans (hs.laws.s2 h3).2.2, fun g hg => (h4 g hg).2 x (h5 x hx).1 (h5 x hx).2⟩⟩

/-- The increasing enumeration of G. -/
noncomputable def en (G : Finset ℚ) : Fin G.card → ℚ := G.orderEmbOfFin rfl

theorem en_mono (G : Finset ℚ) : StrictMono (en G) := (G.orderEmbOfFin rfl).strictMono

theorem en_mem (G : Finset ℚ) (i) : en G i ∈ G := G.orderEmbOfFin_mem rfl i

theorem en_ex {G : Finset ℚ} {x : ℚ} (h : x ∈ G) : ∃ i, en G i = x := by
  have := G.range_orderEmbOfFin rfl
  exact (this ▸ (Finset.mem_coe.2 h) : x ∈ range (G.orderEmbOfFin rfl))

open Classical in
/-- An entry of a sum, as an entry of a template. -/
noncomputable def enc (G : Finset ℚ) (x : ℚ) : ℚ ⊕ₗ Fin G.card := if h : x ∈ G then ir (en_ex h).choose else il x

theorem enc_of {x : ℚ} (h : x ∈ G) : ∃ i, enc G x = ir i ∧ en G i = x := ⟨(en_ex h).choose, by simp [enc, h], (en_ex h).choose_spec⟩

theorem enc_not {x : ℚ} (h : x ∉ G) : enc G x = il x := by simp [enc, h]

theorem ev_enc (x : ℚ) : ev id (en G) (enc G x) = x := by
  by_cases h : x ∈ G
  · obtain ⟨i, h1, h2⟩ := enc_of h
    rw [h1]; exact h2
  · rw [enc_not h]; rfl

theorem ev_enc_c (hc : ∀ x ∈ F, c x = x) {x : ℚ} (hx : x ∈ F ∨ x ∈ G) : ev id (fun i => c (en G i)) (enc G x) = c x := by
  by_cases h : x ∈ G
  · obtain ⟨i, h1, h2⟩ := enc_of h
    rw [h1]; show c (en G i) = c x; rw [h2]
  · rw [enc_not h]; exact (hc x (hx.resolve_right h)).symm

theorem dec_enc (r : List ℚ) : (r.map (enc G)).map (ev id (en G)) = r := by
  rw [List.map_map]
  exact (List.map_congr_left fun x _ => ev_enc x).trans (List.map_id r)

theorem dec_c (hf : Fits S G F T) (hc : ∀ x ∈ F, c x = x) {r : List ℚ} (hr : r ∈ T ∨ ∃ h ∈ G, r = [h]) :
    (r.map (enc G)).map (ev id fun i => c (en G i)) = r.map c := by
  rw [List.map_map]
  refine List.map_congr_left fun x hx => ev_enc_c hc ?_
  rcases hr with ht | ⟨h, hh, rfl⟩
  · exact (hf.2.2 r ht).1 x hx
  · rw [List.mem_singleton.1 hx]; exact Or.inr hh

theorem enc_il {x y : ℚ} (h : enc G x = il y) : x = y ∧ x ∉ G := by
  by_cases hx : x ∈ G
  · obtain ⟨i, h1, -⟩ := enc_of hx
    rw [h1] at h; simp at h
  · rw [enc_not hx] at h; exact ⟨by simpa using h, hx⟩

open Classical in
/-- The template of a step. -/
noncomputable def tp (S : Stage) (G F : Finset ℚ) (T : Finset (List ℚ)) : Tm ℚ := tmpl (toSg S).K (en G) (T.image fun t => t.map (enc G)) F

theorem tp1 (hf : Fits S G F T) {i : Fin G.card} {t : List (ℚ ⊕ₗ Fin G.card)} : (i, t) ∈ (tp S G F T).P1 ↔
    ∃ r, (r ∈ T ∨ ∃ h ∈ G, r = [h]) ∧ t = r.map (enc G) ∧ S.r1 (en G i) r := by
  classical
  refine mem_tmpl1.trans ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩
    rcases h1 with h1 | ⟨j, rfl⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 h1
      exact ⟨r, Or.inl hr, rfl, (congrArg (S.r1 (en G i)) (dec_enc r)).mp h3⟩
    · refine ⟨[en G j], Or.inr ⟨_, en_mem G j, rfl⟩, ?_, h3⟩
      obtain ⟨i', h4, h5⟩ := enc_of (en_mem G j)
      rw [List.map_singleton, h4, (en_mono G).injective h5]; rfl
  · rintro ⟨r, h1, rfl, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with h1 | ⟨x, hx, rfl⟩
      · exact Or.inl (Finset.mem_image_of_mem _ h1)
      · obtain ⟨i', h4, -⟩ := enc_of hx
        exact Or.inr ⟨i', by rw [List.map_singleton, h4]; rfl⟩
    · intro x hx
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
      obtain ⟨rfl, hyG⟩ := enc_il e
      rcases h1 with h1 | ⟨h, hh, rfl⟩
      · exact ((hf.2.2 r h1).1 y hy).resolve_right hyG
      · rw [List.mem_singleton.1 hy] at hyG; exact absurd hh hyG
    · exact (congrArg (S.r1 (en G i)) (dec_enc r)).mpr h3

theorem tp2 {i j : Fin G.card} : (i, j) ∈ (tp S G F T).P2 ↔ S.r2 (en G i) (en G j) := mem_tmpl2

theorem tpx {x} {i : Fin G.card} : (x, i) ∈ (tp S G F T).Px ↔ x ∈ F ∧ S.r2 x (en G i) := mem_tmplx

/-- The relations of the new stage are those of the insertion. -/
theorem copy_ins (hs : Oks (toSg S)) (hf : Fits S G F T) (h : Copy S S' d G F T μ c) {ν : Finset (Fin G.card)} (hν : ∀ i, i ∈ ν ↔ en G i ∈ μ) :
    (toSg S').K = ins (toSg S).K d (tp S G F T) ν (fun i => c (en G i)) := by
  have hE : S'.pts = S.pts ∪ range fun i => c (en G i) := by
    rw [h.pts]; congr 1; ext x
    exact ⟨fun ⟨g, hg, e⟩ => (en_ex hg).imp fun i hi => by simpa [hi] using e, fun ⟨i, hi⟩ => ⟨_, en_mem G i, hi⟩⟩
  refine str_ext hE (fun x l => (h.r1 x l).trans ?_) (fun x y => (h.r2 x y).trans ?_) rfl
  · show _ ↔ Pt (S.pts ∪ range fun i => c (en G i)) l ∧ [x] < l ∧ _
    rw [← hE]
    refine and_congr_right fun hl => and_congr_right fun hx => ⟨?_, ?_⟩
    · rintro ⟨u, hu, h1 | ⟨g, hg, rfl, ⟨t, ht, h2, rfl⟩ | ⟨h2, h3⟩⟩⟩
      · exact Or.inl ⟨(hs.laws.s1 h1).1, u, h1, hu⟩
      · obtain ⟨i, rfl⟩ := en_ex hg
        exact Or.inr ⟨i, rfl, Or.inl ⟨t.map (enc G), (tp1 hf).2 ⟨t, ht, rfl, h2⟩, hu.trans_eq (dec_c hf h.fix ht).symm⟩⟩
      · obtain ⟨i, rfl⟩ := en_ex hg
        refine Or.inr ⟨i, rfl, Or.inr ⟨(hν i).2 h2, ?_⟩⟩
        rcases h3 with rfl | h3
        · exact Or.inl hu
        · exact Or.inr ⟨u, h3, hu⟩
    · rintro (⟨-, u, h1, hu⟩ | ⟨i, rfl, ⟨t, ht, hu⟩ | ⟨h2, h3⟩⟩)
      · exact ⟨u, hu, Or.inl h1⟩
      · obtain ⟨r, hr, rfl, h2⟩ := (tp1 hf).1 ht
        exact ⟨r.map c, hu.trans_eq (dec_c hf h.fix hr), Or.inr ⟨_, en_mem G i, rfl, Or.inl ⟨r, hr, h2, rfl⟩⟩⟩
      · rcases h3 with h3 | ⟨u, h3, hu⟩
        · exact ⟨_, h3, Or.inr ⟨_, en_mem G i, rfl, Or.inr ⟨(hν i).1 h2, Or.inl rfl⟩⟩⟩
        · exact ⟨u, hu, Or.inr ⟨_, en_mem G i, rfl, Or.inr ⟨(hν i).1 h2, Or.inr h3⟩⟩⟩
  · refine or_congr Iff.rfl (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
    · rintro ⟨g, hg, rfl, z, hz, h1, h2⟩
      obtain ⟨i, rfl⟩ := en_ex hg
      exact ⟨i, rfl, z, h1.imp Eq.symm id, tpx.2 ⟨hz, h2⟩⟩
    · rintro ⟨i, rfl, z, h1, h2⟩
      exact ⟨_, en_mem G i, rfl, z, (tpx.1 h2).1, h1.imp Eq.symm id, (tpx.1 h2).2⟩
    · rintro ⟨g, hg, h', hh, rfl, rfl, h1⟩
      obtain ⟨i, rfl⟩ := en_ex hg
      obtain ⟨j, rfl⟩ := en_ex hh
      exact ⟨i, j, rfl, rfl, tp2.2 h1⟩
    · rintro ⟨i, j, rfl, rfl, h1⟩
      exact ⟨_, en_mem G i, _, en_mem G j, rfl, rfl, tp2.1 h1⟩

open Classical in
/-- **A step is an insertion.** -/
theorem step_nx (hs : Oks (toSg S)) (h : Step S S' d G F T μ) : ∃ d P ν w, Nx (toSg S) (toSg S') d P ν w := by
  obtain ⟨hf, ha, c, hc⟩ := h
  have hpos : Pos (toSg S).K d fun i => c (en G i) := ⟨fun i j h => hc.mono _ (en_mem G i) _ (en_mem G j) (en_mono G h),
    fun i => (hc.place _ (en_mem G i)).1, fun e he hed i => (hc.place _ (en_mem G i)).2 e he hed⟩
  have old : (toSg S').old = insert (toSg S').K.E (toSg S).old := hc.old
  cases ha with
  | down₁ b h1 h2 h3 h4 =>
    refine ⟨d, tp S G F T, ∅, _, ⟨Mv.d1 d b _ (en G) _ F h1 (en_mono G) (fun i => ⟨hf.1 _ (en_mem G i), h2 _ (en_mem G i)⟩) (fun i t ht => ?_)
      fun x hx => ⟨hf.2.1 x hx, h4 x hx⟩, hpos, copy_ins hs hf hc (fun i => ⟨fun h => absurd h (Finset.notMem_empty i), fun h => h.elim⟩), old⟩⟩
    obtain ⟨r, hr, rfl, -⟩ := (tp1 hf).1 ht
    refine (dec_enc r).trans_lt ?_
    rcases hr with hr | ⟨g, hg, rfl⟩
    · exact h3 r hr
    · exact (h2 g hg).2
  | down₂ b h1 h2 h3 h4 =>
    refine ⟨d, tp S G F T, Finset.univ.filter fun i : Fin G.card => S.r1 (en G i) [b], _, ⟨Mv.d2 d b _ (en G) _ F h1 (en_mono G) (fun i => ⟨hf.1 _ (en_mem G i), h2 _ (en_mem G i)⟩)
      (fun x hx => ⟨hf.2.1 x hx, h3 x hx⟩) (fun x i hx hx' => ?_), hpos, copy_ins hs hf hc fun i => ?_, old⟩⟩
    · obtain ⟨y, hy, e, h5⟩ := h4 x _ (en_mem G i) hx hx'
      exact ⟨y, hy, e.imp Eq.symm id, h5⟩
    · exact ⟨fun h => ⟨en_mem G i, (Finset.mem_filter.1 h).2⟩, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ i, h.2⟩⟩
  | up₂ M a h1 h2 h3 h4 h5 =>
    exact ⟨d, tp S G F T, ∅, _, ⟨Mv.u M a d _ (en G) _ F h1 h2 h3 (en_mono G) (fun i => ⟨hf.1 _ (en_mem G i), h4 _ (en_mem G i)⟩) h5, hpos,
      copy_ins hs hf hc (fun i => ⟨fun h => absurd h (Finset.notMem_empty i), fun h => h.elim⟩), old⟩⟩

end step

/-! ## The start -/

theorem start_laws (k : ℕ) : Laws (toSg (start k)).K := by
  have ss : ∀ {i j : ℕ}, i < j → ([(i : ℚ)] : List ℚ) < [(j : ℚ)] := fun h => single_lt_single.2 (by exact_mod_cast h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x l ⟨h1, h2, i, j, ij, jk, rfl, h3⟩; exact ⟨⟨i, ij.trans jk, rfl⟩, h1, h2⟩
  · rintro x y ⟨i, j, ij, jk, rfl, rfl⟩; exact ⟨⟨i, ij.trans jk, rfl⟩, ⟨j, jk, rfl⟩, by exact_mod_cast ij⟩
  · rintro x l t ⟨h1, h2, i, j, ij, jk, rfl, h3⟩ hl hx hlt; exact ⟨hl, hx, i, j, ij, jk, rfl, hlt.trans h3⟩
  · rintro x y ⟨i, j, ij, jk, rfl, rfl⟩
    exact ⟨pt_single.2 ⟨j, jk, rfl⟩, ss ij, i, j, ij, jk, rfl, le_rfl⟩
  · rintro x y l ⟨h1, h2, i, j, ij, jk, rfl, h3⟩ ⟨h4, h5, i', j', ij', jk', rfl, h6⟩
    have h7 := h2.trans h5
    exact ⟨h4, h7, i, j', by exact_mod_cast single_lt_single.1 (h7.trans_le h6), jk', rfl, h6⟩
  · rintro x y z ⟨i, j, ij, jk, rfl, rfl⟩ ⟨i', j', ij', jk', e, rfl⟩
    obtain rfl : j = i' := by exact_mod_cast e
    exact ⟨i, j', ij.trans ij', jk', rfl, rfl⟩
  · rintro x y z ⟨i, j, ij, jk, rfl, rfl⟩ ⟨-, -, i', j', ij', jk', rfl, -⟩ h
    exact ⟨i, i', by exact_mod_cast h, ij'.trans jk', rfl, rfl⟩

theorem start_fin (k : ℕ) : (start k).pts.Finite := (Set.finite_range fun i : Fin k => ((i : ℕ) : ℚ)).subset (by
  rintro x ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩)

/-- The first two clauses of `Generation` suffice here. -/
theorem sq_of {k : ℕ} {s : ℕ → Stage} (hs : s 0 = start k) (hst : ∀ n, s (n + 1) = s n ∨ ∃ d G F T μ, Step (s n) (s (n + 1)) d G F T μ) :
    Sq fun n => toSg (s n) := by
  have h0 : Oks (toSg (s 0)) := by
    rw [hs]
    exact ⟨start_laws k, start_fin k, fun M hM => by rw [show M = (toSg (start k)).K.E from hM]; exact hs_self _⟩
  have ok : ∀ n, Oks (toSg (s n)) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rcases hst n with h | ⟨d, G, F, T, μ, h⟩
      · rw [h]; exact ih
      · obtain ⟨d, P, ν, w, h⟩ := step_nx ih h
        exact nx_ok ih h
  refine ⟨h0.laws, h0.fin, by rw [hs]; rfl, fun n => ?_⟩
  rcases hst n with h | ⟨d, G, F, T, μ, h⟩
  · exact Or.inl (by rw [h])
  · exact Or.inr (step_nx (ok n) h)

section gen

variable {k : ℕ} {s : ℕ → Stage} (hg : Generation k s)

include hg

theorem gen_sq : Sq fun n => toSg (s n) := sq_of hg.start hg.step

/-- The union. -/
abbrev U (s : ℕ → Stage) : Str ℚ := un fun n => toSg (s n)

omit hg in
theorem u_E : (U s).E = ⋃ n, (s n).pts := by ext x; simp [U, un, toSg]

theorem u_r1 {m x l} (hx : x ∈ (s m).pts) (hl : Pt (s m).pts l) : (U s).R1 x l ↔ (s m).r1 x l := by
  have hq := gen_sq hg
  constructor
  · rintro ⟨n, h⟩
    rcases le_total m n with h1 | h1
    · exact ((sq_mono hq h1).2.1 x hx l hl).1 h
    · have hL := (sq_ok hq n).laws.s1 h
      exact ((sq_mono hq h1).2.1 x hL.1 l hL.2.1).2 h
  · exact fun h => ⟨m, h⟩

theorem u_r2 {m x y} (hy : y ∈ (s m).pts) : (U s).R2 x y ↔ (s m).r2 x y := by
  have hq := gen_sq hg
  constructor
  · rintro ⟨n, h⟩
    rcases le_total m n with h1 | h1
    · exact ((sq_mono hq h1).2.2 x y hy).1 h
    · exact ((sq_mono hq h1).2.2 x y ((sq_ok hq n).laws.s2 h).2.1).2 h
  · exact fun h => ⟨m, h⟩

theorem u_mono {m n : ℕ} (h : m ≤ n) : (s m).pts ⊆ (s n).pts := (sq_mono (gen_sq hg) h).1

theorem u_stage {X : Set ℚ} (hX : X.Finite) (hE : X ⊆ (U s).E) : ∃ m, ∀ n ≥ m, X ⊆ (s n).pts := by
  induction X, hX using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ _ => empty_subset _⟩
  | @insert a X _ _ ih =>
    obtain ⟨m, hm⟩ := ih ((subset_insert _ _).trans hE)
    obtain ⟨k, hk⟩ := hE (mem_insert _ _)
    exact ⟨max m k, fun n hn => insert_subset (u_mono hg ((le_max_right m k).trans hn) hk) (hm n ((le_max_left m k).trans hn))⟩

theorem u_list (l : List ℚ) (hl : ∀ x ∈ l, x ∈ (U s).E) : ∃ m, ∀ n ≥ m, ∀ x ∈ l, x ∈ (s n).pts := u_stage hg (List.finite_toSet l) hl

theorem u_laws : Laws (U s) := by
  have hO := fun n => (sq_ok (gen_sq hg) n).laws
  have up1 : ∀ {m n x l}, m ≤ n → (s m).r1 x l → (s n).r1 x l := fun {m n x l} h h1 =>
    ((sq_mono (gen_sq hg) h).2.1 x ((hO m).s1 h1).1 l ((hO m).s1 h1).2.1).2 h1
  have up2 : ∀ {m n x l}, m ≤ n → (s m).r2 x l → (s n).r2 x l := fun {m n x l} h h1 =>
    ((sq_mono (gen_sq hg) h).2.2 x l ((hO m).s2 h1).2.1).2 h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x l ⟨n, h⟩
    have := (hO n).s1 h
    exact ⟨⟨n, this.1⟩, ⟨fun y hy => ⟨n, this.2.1.1 y hy⟩, this.2.1.2⟩, this.2.2⟩
  · rintro x y ⟨n, h⟩
    have := (hO n).s2 h
    exact ⟨⟨n, this.1⟩, ⟨n, this.2.1⟩, this.2.2⟩
  · rintro x l t ⟨n, h⟩ hl hx hlt
    obtain ⟨m, hm⟩ := u_list hg l hl.1
    exact ⟨max m n, (hO _).btw (up1 (le_max_right m n) h) ⟨hm _ (le_max_left m n), hl.2⟩ hx hlt⟩
  · rintro x y ⟨n, h⟩; exact ⟨n, (hO n).sub h⟩
  · rintro x y l ⟨m, h⟩ ⟨n, h'⟩; exact ⟨max m n, (hO _).tr1 (up1 (le_max_left m n) h) (up1 (le_max_right m n) h')⟩
  · rintro x y l ⟨m, h⟩ ⟨n, h'⟩; exact ⟨max m n, (hO _).tr2 (up2 (le_max_left m n) h) (up2 (le_max_right m n) h')⟩
  · rintro x y l ⟨m, h⟩ ⟨n, h'⟩ hxy; exact ⟨max m n, (hO _).mix (up2 (le_max_left m n) h) (up1 (le_max_right m n) h') hxy⟩

/-- What a step gives in the union: a realization of P is copied. -/
theorem u_copy {m d F T μ} {P : Tm ℚ} {g : Fin P.n → ℚ} (h : Step (s m) (s (m + 1)) d (Finset.univ.image g) F T μ) (hP : Rea (U s) P id g)
    (hF : ∀ x, P.Par x → x ∈ F) (hT : ∀ i t, (i, t) ∈ P.P1 → t.map (ev id g) ∈ T) {H : Finset ℚ} (hH : ∀ x ∈ H, x ∈ (s m).pts ∧ x < d) :
    ∃ g', Cop (U s) P d H g' ∧ ∀ i, g i ∈ μ → (U s).R1 (g' i) [d] := by
  obtain ⟨hf, ha, c, hc⟩ := h
  obtain ⟨hd, hb⟩ := allowed_below (sq_ok (gen_sq hg) m) ha
  have gG : ∀ i, g i ∈ Finset.univ.image g := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let X : Set ℚ := {x | x ∈ F ∨ x ∈ Finset.univ.image g}
  have new : ∀ x ∈ Finset.univ.image g, c x ∈ (s (m + 1)).pts := fun x hx => by rw [hc.pts]; exact Or.inr ⟨x, hx, rfl⟩
  have cm : ∀ x ∈ X, ∀ y ∈ X, x < y → c x < c y := by
    rintro x (hx | hx) y (hy | hy) l
    · rw [hc.fix x hx, hc.fix y hy]; exact l
    · rw [hc.fix x hx]; exact (hc.place y hy).2 x (hf.2.1 x hx) (hb x hx).1
    · exact absurd l (not_lt.2 ((hb y hy).2 x hx).le)
    · exact hc.mono x hx y hy l
  have cE : ∀ x ∈ X, c x ∈ (s (m + 1)).pts := by
    rintro x (hx | hx)
    · rw [hc.fix x hx, hc.pts]; exact Or.inl (hf.2.1 x hx)
    · exact new x hx
  have cc : ∀ {i t}, (i, t) ∈ P.P1 → t.map (ev id fun i => c (g i)) = (t.map (ev id g)).map c := fun {i t} h => by
    rw [map_ev (f := c) (φ := id) (w := g) (ψ := id) (g := fun i => c (g i)) (fun x hx => hc.fix x (hF x (Or.inr ⟨i, t, h, hx⟩))) fun _ => rfl]
  refine ⟨fun i => c (g i), ⟨⟨fun i j h => hc.mono _ (gG i) _ (gG j) (hP.mono h), fun i => ⟨m + 1, new _ (gG i)⟩, fun i t h => ?_, fun i j h => ?_, fun x i h => ?_⟩,
    fun i => ⟨(hc.place _ (gG i)).1, fun h hh => (hc.place _ (gG i)).2 h (hH h hh).1 (hH h hh).2⟩⟩, fun i hi => ?_⟩
  · have hs := hf.2.2 _ (hT i t h)
    have r := (u_r1 hg (hf.1 _ (gG i)) ⟨fun x hx => (hs.1 x hx).elim (hf.2.1 x) (hf.1 x), hs.2⟩).1 (hP.r1 i t h)
    rw [cc h]
    refine ⟨m + 1, (hc.r1 _ _).2 ⟨Pt.map hs cm cE, map_lt_on (l := [g i]) (s := X) cm (fun y hy => by rw [List.mem_singleton.1 hy]; exact Or.inr (gG i)) hs.1 ((sq_ok (gen_sq hg) m).laws.s1 r).2.2, _, le_rfl,
      Or.inr ⟨g i, gG i, rfl, Or.inl ⟨_, Or.inl (hT i t h), r, rfl⟩⟩⟩⟩
  · exact ⟨m + 1, (hc.r2 _ _).2 (Or.inr (Or.inr ⟨_, gG i, _, gG j, rfl, rfl, (u_r2 hg (hf.1 _ (gG j))).1 (hP.r2 i j h)⟩))⟩
  · exact ⟨m + 1, (hc.r2 _ _).2 (Or.inr (Or.inl ⟨_, gG i, rfl, x, hF x (Or.inl ⟨i, h⟩), Or.inl rfl, (u_r2 hg (hf.1 _ (gG i))).1 (hP.rx x i h)⟩))⟩
  · refine ⟨m + 1, (hc.r1 _ _).2 ⟨pt_single.2 ?_, single_lt_single.2 (hc.place _ (gG i)).1, [d], le_rfl, Or.inr ⟨_, gG i, rfl, Or.inr ⟨hi, Or.inl rfl⟩⟩⟩⟩
    rw [hc.pts]; exact Or.inl hd

/-- The targets of a realization. -/
noncomputable def tgs (P : Tm ℚ) (g : Fin P.n → ℚ) : Finset (List ℚ) := by
  classical exact P.tg.image fun t => t.map (ev id g)

omit hg in
theorem mem_tgs {P : Tm ℚ} {g : Fin P.n → ℚ} {t} : t ∈ tgs P g ↔ ∃ i r, (i, r) ∈ P.P1 ∧ t = r.map (ev id g) := by
  classical
  unfold tgs
  rw [Finset.mem_image]
  exact ⟨fun ⟨r, h, e⟩ => let ⟨i, h⟩ := mem_tg.1 h; ⟨i, r, h, e.symm⟩, fun ⟨i, r, h, e⟩ => ⟨r, mem_tg.2 ⟨i, h⟩, e.symm⟩⟩

theorem u_fits {P : Tm ℚ} {g : Fin P.n → ℚ} (hP : Rea (U s) P id g) {F : Finset ℚ} (hF : ∀ x, P.Par x → x ∈ F) {n : ℕ} (hFn : ∀ x ∈ F, x ∈ (s n).pts)
    (hgn : ∀ i, g i ∈ (s n).pts) : Fits (s n) (Finset.univ.image g) F (tgs P g) := by
  refine ⟨fun x hx => ?_, hFn, fun t ht => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact hgn i
  · obtain ⟨i, r, h, rfl⟩ := mem_tgs.1 ht
    refine ⟨fun x hx => ?_, ((u_laws hg).s1 (hP.r1 i r h)).2.1.2⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    induction z using Lex.rec with | _ z =>
    rcases z with x | j
    · exact Or.inl (hF x (Or.inr ⟨i, r, h, hz⟩))
    · exact Or.inr (Finset.mem_image_of_mem g (Finset.mem_univ j))

theorem u_ref1 {a : ℚ} {b : List ℚ} (hab : (U s).R1 a b) : Ref1 (U s) a b := by
  classical
  have hI := u_laws hg
  intro P hPa g hP hgb ht H hH
  obtain ⟨F, hF⟩ := par_finite P
  obtain ⟨n1, h1⟩ := u_stage hg (X := ↑F ∪ ↑H ∪ range g ∪ {a}) (((F.finite_toSet.union H.finite_toSet).union (finite_range g)).union (finite_singleton a)) (by
    rintro x (((hx | hx) | ⟨i, rfl⟩) | rfl)
    exacts [par_mem hI hP ((hF x).1 hx), (hH x hx).1, hP.mem i, (hI.s1 hab).1])
  obtain ⟨n2, h2⟩ := u_list hg b (hI.s1 hab).2.1.1
  let n := max n1 n2
  have h1 := h1 n (le_max_left _ _)
  have h2 := h2 n (le_max_right _ _)
  have hF' : ∀ x ∈ F, x ∈ (s n).pts := fun x hx => h1 (Or.inl (Or.inl (Or.inl hx)))
  have hg' : ∀ i, g i ∈ (s n).pts := fun i => h1 (Or.inl (Or.inr ⟨i, rfl⟩))
  have ha := (u_r1 hg (h1 (Or.inr rfl)) ⟨h2, (hI.s1 hab).2.1.2⟩).1 hab
  obtain ⟨m, hm, h⟩ := hg.all n a (Finset.univ.image g) F (tgs P g) ∅ (u_fits hg hP (fun x hx => (hF x).2 hx) hF' hg') (Allowed.down₁ b ha
    (fun x hx => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact hgb i) (fun t h' => by obtain ⟨i, r, h, rfl⟩ := mem_tgs.1 h'; exact ht i r h)
    fun x hx => hPa x ((hF x).1 hx))
  obtain ⟨g', h3, -⟩ := u_copy hg h hP (fun x hx => (hF x).2 hx) (fun i t h => mem_tgs.2 ⟨i, t, h, rfl⟩) (H := H)
    fun x hx => ⟨u_mono hg hm (h1 (Or.inl (Or.inl (Or.inr hx)))), (hH x hx).2⟩
  exact ⟨g', h3⟩

theorem u_ref2 {a b : ℚ} (hab : (U s).R2 a b) : Ref2 (U s) a b := by
  classical
  have hI := u_laws hg
  intro P hPa g hP hgb H hH
  obtain ⟨F, hF⟩ := par_finite P
  obtain ⟨n, h1⟩ := u_stage hg (X := ↑F ∪ ↑H ∪ range g ∪ {a, b}) (((F.finite_toSet.union H.finite_toSet).union (finite_range g)).union (by simp)) (by
    rintro x (((hx | hx) | ⟨i, rfl⟩) | (rfl | rfl))
    exacts [par_mem hI hP ((hF x).1 hx), (hH x hx).1, hP.mem i, (hI.s2 hab).1, (hI.s2 hab).2.1])
  have h1 := h1 n le_rfl
  have hfin : (s n).pts.Finite := (sq_ok (gen_sq hg) n).fin
  let F' : Finset ℚ := hfin.toFinset.filter (· < a)
  have hF' : ∀ x, x ∈ F' ↔ x ∈ (s n).pts ∧ x < a := fun x => by simp [F']
  have hg' : ∀ i, g i ∈ (s n).pts := fun i => h1 (Or.inl (Or.inr ⟨i, rfl⟩))
  have hPF : ∀ x, P.Par x → x ∈ F' := fun x hx => (hF' x).2 ⟨h1 (Or.inl (Or.inl (Or.inl ((hF x).2 hx)))), hPa x hx⟩
  have hbE : b ∈ (s n).pts := h1 (Or.inr (Or.inr rfl))
  obtain ⟨m, hm, h⟩ := hg.all n a (Finset.univ.image g) F' (tgs P g) _ (u_fits hg hP hPF (fun x hx => ((hF' x).1 hx).1) hg') (Allowed.down₂ b
    ((u_r2 hg hbE).1 hab) (fun x hx => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact hgb i) (fun x hx => ((hF' x).1 hx).2)
    fun x g _ h3 h4 => ⟨x, (hF' x).2 ⟨((sq_ok (gen_sq hg) n).laws.s2 h3).1, ((sq_ok (gen_sq hg) n).laws.s2 h3).2.2⟩, Or.inl rfl, h4⟩)
  obtain ⟨g', h3, h4⟩ := u_copy hg h hP hPF (fun i t h => mem_tgs.2 ⟨i, t, h, rfl⟩) (H := H)
    fun x hx => ⟨u_mono hg hm (h1 (Or.inl (Or.inl (Or.inr hx)))), (hH x hx).2⟩
  exact ⟨g', h3, fun i hi => h4 i ⟨Finset.mem_image_of_mem g (Finset.mem_univ i), (u_r1 hg (hg' i) (pt_single.2 hbE)).1 hi⟩⟩

theorem u_up {a b : ℚ} (hab : (U s).R2 a b) : Up (U s) a b := by
  classical
  have hI := u_laws hg
  intro P hPa hco H hH
  obtain ⟨F, hF⟩ := par_finite P
  have hFE : ∀ x ∈ F, x ∈ (U s).E := fun x hx => by
    obtain ⟨g, hg, -⟩ := hco ∅ (by simp [Bel])
    exact par_mem hI hg ((hF x).1 hx)
  obtain ⟨m, h1⟩ := u_stage hg (X := ↑F ∪ ↑H ∪ {a, b}) ((F.finite_toSet.union H.finite_toSet).union (by simp)) (by
    rintro x ((hx | hx) | (rfl | rfl))
    exacts [hFE x hx, (hH x hx).1, (hI.s2 hab).1, (hI.s2 hab).2.1])
  have hfin : (s m).pts.Finite := (sq_ok (gen_sq hg) m).fin
  obtain ⟨g, hP, hg2⟩ := hco (hfin.toFinset.filter (· < a)) fun x hx => by
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hx
    exact ⟨⟨m, hfin.mem_toFinset.1 h2⟩, h3⟩
  obtain ⟨n', h2⟩ := u_stage hg (finite_range g) (by rintro x ⟨i, rfl⟩; exact hP.mem i)
  let n := max m n'
  have hmn : m ≤ n := le_max_left _ _
  have hg' : ∀ i, g i ∈ (s n).pts := fun i => h2 n (le_max_right _ _) ⟨i, rfl⟩
  have hF' : ∀ x ∈ F, x ∈ (s m).pts := fun x hx => h1 m le_rfl (Or.inl (Or.inl hx))
  obtain ⟨m', hm', h⟩ := hg.all n b (Finset.univ.image g) F (tgs P g) ∅ (u_fits hg hP (fun x hx => (hF x).2 hx) (fun x hx => u_mono hg hmn (hF' x hx)) hg')
    (Allowed.up₂ (s m).pts a (sq_old_mem (gen_sq hg) hmn) (h1 m le_rfl (Or.inr (Or.inl rfl))) ((u_r2 hg (h1 n hmn (Or.inr (Or.inr rfl)))).1 hab) (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨(hg2 i).1, fun z hz hza => (hg2 i).2 z (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hz, hza⟩)⟩) fun x hx => ⟨hF' x hx, hPa x ((hF x).1 hx)⟩)
  obtain ⟨g', h3, -⟩ := u_copy hg h hP (fun x hx => (hF x).2 hx) (fun i t h => mem_tgs.2 ⟨i, t, h, rfl⟩) (H := H)
    fun x hx => ⟨u_mono hg (hmn.trans hm') (h1 m le_rfl (Or.inl (Or.inr hx))), (hH x hx).2⟩
  exact ⟨g', h3⟩

/-- **In the union of a generation the laws hold and all relations reflect.** -/
theorem gen_rfl : Rfl (U s) := ⟨u_laws hg, u_ref1 hg, fun h => ⟨u_ref2 hg h, u_up hg h⟩⟩

end gen

end LogicUnity.CoreTwo
