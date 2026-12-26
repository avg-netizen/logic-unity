-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadFreeExtStart; 270 of 312 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadFreeExtCover

/-! # RoadFreeExtStart

27 of the 27 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadFree:
`io`, `iq`, `io_lt`, `iq_lt`, `io_lt_iq`, `io_inj`, `iq_inj`, `io_ne_iq`, `io_or_iq`, `Gd`, `Sta`, `w0`,
`st0`, `w0_mono`, `io_lt_w0`, `pt_cases`, `ev0_mono`, `st0_laws`, `Inv`, `st0_inv`.
-/

namespace LogicUnity.CrossRepo.RoadFree

open Set

variable {A : Type*} [LinearOrder A]

abbrev io (x : A) : A ⊕ₗ ℚ := toLex (Sum.inl x)

abbrev iq (q : ℚ) : A ⊕ₗ ℚ := toLex (Sum.inr q)

theorem io_lt {x y : A} : io x < io y ↔ x < y := Sum.Lex.inl_lt_inl_iff

theorem iq_lt {p q : ℚ} : iq (A := A) p < iq q ↔ p < q := Sum.Lex.inr_lt_inr_iff

theorem io_lt_iq (x : A) (q : ℚ) : io x < iq q := Sum.Lex.inl_lt_inr _ _

theorem io_inj {x y : A} : io x = io y ↔ x = y := by simp

theorem iq_inj {p q : ℚ} : iq (A := A) p = iq q ↔ p = q := by simp

theorem io_ne_iq {x : A} {q : ℚ} : io x ≠ iq q := (io_lt_iq x q).ne

theorem io_or_iq (z : A ⊕ₗ ℚ) : (∃ x, z = io x) ∨ ∃ q, z = iq q := by
  induction z using Lex.rec with | _ z =>
  rcases z with x | q
  exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨q, rfl⟩]

/-- A structure with good points, ready to be extended. -/
structure Gd (N : Str A) : Prop where
  laws : Laws N
  gE : ∀ c ∈ N.G, c ∈ N.E
  g1 : ∀ {c l}, c ∈ N.G → Pt N.E l → [c] < l → N.R1 c l
  g2 : ∀ {c g}, g ∈ N.G → N.R1 c [g] → c ∈ N.G
  g3 : ∀ {x c}, c ∈ N.G → (∀ H, Bel N c H → ∃ y, N.R2 x y ∧ y < c ∧ ∀ h ∈ H, h < y) → N.R2 x c

/-- Q satisfies the laws when put above all of N, with relations to N only from good points -/
structure Sta (N : Str A) (Q : Tm A) : Prop where
  clo : Clo N Q
  good : ∀ {x i}, (x, i) ∈ Q.Px → x ∈ N.G
  up : ∀ {x i y}, (x, i) ∈ Q.Px → y ∈ N.G → x < y → N.R2 x y

/-- the i-th new point at the start -/
def w0 {n : ℕ} (i : Fin n) : A ⊕ₗ ℚ := iq ((i : ℕ) : ℚ)

/-- the start: Q above all of N -/
def st0 (N : Str A) (Q : Tm A) : Str (A ⊕ₗ ℚ) where
  E := io '' N.E ∪ range (w0 (n := Q.n))
  R1 x l := Pt (io '' N.E ∪ range (w0 (n := Q.n))) l ∧ [x] < l ∧
    ((∃ x', x = io x' ∧ (x' ∈ N.G ∨ ∃ l', l = l'.map io ∧ N.R1 x' l')) ∨
      ∃ i t, x = w0 i ∧ (i, t) ∈ Q.P1 ∧ l ≤ t.map (ev io w0))
  R2 x y := (∃ x' y', x = io x' ∧ y = io y' ∧ N.R2 x' y') ∨
    (∃ x' i, x = io x' ∧ y = w0 i ∧ Via N Q x' i) ∨ ∃ i j, x = w0 i ∧ y = w0 j ∧ (i, j) ∈ Q.P2
  G := io '' N.G

theorem w0_mono {n : ℕ} : StrictMono (w0 (A := A) (n := n)) := fun i j h =>
  iq_lt.2 (by exact_mod_cast h)

theorem w0_ne {n : ℕ} {i : Fin n} {x : A} : w0 i ≠ io x := fun h => io_ne_iq h.symm

theorem io_lt_w0 {n : ℕ} (i : Fin n) (x : A) : io x < w0 i := io_lt_iq _ _

/-- a sum either lies in N, or begins with a new point -/
theorem pt_cases {E : Set A} {W : Set (A ⊕ₗ ℚ)} (hW : ∀ z ∈ W, ∃ q, z = iq q)
    {l : List (A ⊕ₗ ℚ)} (hl : Pt (io '' E ∪ W) l) :
    (∃ l', l = l'.map io ∧ Pt E l') ∨ ∃ z ∈ W, ∃ t, l = z :: t := by
  cases l with
  | nil => exact Or.inl ⟨[], rfl, by simp [Pt]⟩
  | cons z t =>
    rcases hl.1 z (by simp) with ⟨x, hx, rfl⟩ | hz
    · left
      have h1 : ∀ e ∈ io x :: t, ∃ y ∈ E, io y = e := by
        intro e he
        rcases hl.1 e he with h | h
        · exact h
        · obtain ⟨q, rfl⟩ := hW e h
          exact absurd (hl.le_head _ he) (not_le.2 (io_lt_iq x q))
      obtain ⟨l', h2⟩ : ∃ l' : List A, l'.map io = io x :: t := by
        have h3 : (io x :: t) ∈ range (List.map (io (A := A))) := by
          rw [Set.range_list_map]
          intro e he
          obtain ⟨y, -, h⟩ := h1 e he
          exact ⟨y, h⟩
        exact h3
      refine ⟨l', h2.symm, ?_, ?_⟩
      · intro e he
        obtain ⟨y, hy, h3⟩ := h1 (io e) (h2 ▸ List.mem_map_of_mem he)
        exact io_inj.1 h3 ▸ hy
      · have := hl.2
        rw [← h2, List.pairwise_map] at this
        exact this.imp fun {a b} h => by
          by_contra h'
          exact absurd (io_lt.2 (not_le.1 h')) (not_lt.2 h)
    · exact Or.inr ⟨z, hz, t, rfl⟩

theorem not_iq_le_map {q : ℚ} {l' : List A} : ¬ [iq q] ≤ l'.map (io (A := A)) := by
  intro h
  obtain ⟨a, t, h1, h2⟩ := single_le.1 h
  cases l' with
  | nil => simp at h1
  | cons x l' =>
    rw [List.map_cons, List.cons.injEq] at h1
    rw [← h1.1] at h2
    exact absurd h2 (not_le.2 (io_lt_iq x q))

theorem map_io_le {l l' : List A} : l.map io ≤ l'.map io ↔ l ≤ l' :=
  map_le_iff (s := univ) (fun _ _ _ _ h => io_lt.2 h) (by simp) (by simp)

theorem map_io_lt {l l' : List A} : l.map io < l'.map io ↔ l < l' :=
  map_lt_iff (s := univ) (fun _ _ _ _ h => io_lt.2 h) (by simp) (by simp)

theorem pt_map_io {E : Set A} {W : Set (A ⊕ₗ ℚ)} {l : List A} (hl : Pt E l) :
    Pt (io '' E ∪ W) (l.map io) :=
  hl.map (fun _ _ _ _ h => io_lt.2 h) fun x hx => Or.inl ⟨x, hx, rfl⟩

section start

variable {N : Str A} {Q : Tm A}

theorem Via.good (hN : Gd N) (hQ : Sta N Q) {x i} (h : Via N Q x i) : x ∈ N.G := by
  obtain ⟨x', h | h, h'⟩ := h
  · exact h ▸ hQ.good h'
  · exact hN.g2 (hQ.good h') (hN.laws.sub h)

theorem ev0_mono (hQ : Sta N Q) :
    ∀ x ∈ Ov (n := Q.n) {x | Q.Par x}, ∀ y ∈ Ov (n := Q.n) {x | Q.Par x}, x < y →
      ev io w0 x < ev io (w0 (A := A)) y :=
  ev_mono w0_mono (fun _ _ _ _ h => io_lt.2 h) fun x _ i => io_lt_w0 i x

theorem w0_le_iff (hQ : Sta N Q) {i j t} (h : (i, t) ∈ Q.P1) :
    [w0 j] ≤ t.map (ev io (w0 (A := A))) ↔ [ir j] ≤ t :=
  map_le_iff (l := [ir j]) (ev0_mono hQ) (ov_ir j) (ov_par h)

theorem st0_laws (hN : Gd N) (hQ : Sta N Q) : Laws (st0 N Q) := by
  have hW : ∀ z ∈ range (w0 (A := A) (n := Q.n)), ∃ q, z = iq q := by
    rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
  have hK := hN.laws
  have hi := (w0_mono (A := A) (n := Q.n)).injective
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x l ⟨h1, h2, h3⟩
    refine ⟨?_, h1, h2⟩
    rcases h3 with ⟨x', rfl, h | ⟨l', -, h⟩⟩ | ⟨i, t, rfl, -⟩
    · exact Or.inl ⟨x', hN.gE _ h, rfl⟩
    · exact Or.inl ⟨x', (hK.s1 h).1, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro x y (⟨x', y', rfl, rfl, h⟩ | ⟨x', i, rfl, rfl, h⟩ | ⟨i, j, rfl, rfl, h⟩)
    · have := hK.s2 h
      exact ⟨Or.inl ⟨_, this.1, rfl⟩, Or.inl ⟨_, this.2.1, rfl⟩, io_lt.2 this.2.2⟩
    · exact ⟨Or.inl ⟨_, hN.gE _ (h.good hN hQ), rfl⟩, Or.inr ⟨i, rfl⟩, io_lt_w0 i x'⟩
    · exact ⟨Or.inr ⟨i, rfl⟩, Or.inr ⟨j, rfl⟩, w0_mono (hQ.clo.c3 h).1⟩
  · rintro x l t ⟨-, -, h⟩ hl hx hlt
    refine ⟨hl, hx, ?_⟩
    rcases h with ⟨x', rfl, h | ⟨l', rfl, h⟩⟩ | ⟨i, t', rfl, h, h'⟩
    · exact Or.inl ⟨x', rfl, Or.inl h⟩
    · rcases pt_cases hW hl with ⟨m, rfl, hm⟩ | ⟨z, hz, s, rfl⟩
      · exact Or.inl ⟨x', rfl, Or.inr ⟨m, rfl, hK.btw h hm (map_io_lt.1 hx) (map_io_le.1 hlt)⟩⟩
      · obtain ⟨q, rfl⟩ := hW z hz
        exact absurd ((single_le_cons.2 le_rfl).trans hlt) not_iq_le_map
    · exact Or.inr ⟨i, t', rfl, h, hlt.trans h'⟩
  · rintro x y (⟨x', y', rfl, rfl, h⟩ | ⟨x', i, rfl, rfl, h⟩ | ⟨i, j, rfl, rfl, h⟩)
    · have := hK.s2 h
      exact ⟨pt_single.2 (Or.inl ⟨_, this.2.1, rfl⟩), single_lt_single.2 (io_lt.2 this.2.2),
        Or.inl ⟨x', rfl, Or.inr ⟨[y'], rfl, hK.sub h⟩⟩⟩
    · exact ⟨pt_single.2 (Or.inr ⟨i, rfl⟩), single_lt_single.2 (io_lt_w0 i x'),
        Or.inl ⟨x', rfl, Or.inl (h.good hN hQ)⟩⟩
    · obtain ⟨h1, t, h2, h3⟩ := hQ.clo.c3 h
      exact ⟨pt_single.2 (Or.inr ⟨j, rfl⟩), single_lt_single.2 (w0_mono h1),
        Or.inr ⟨i, t, rfl, h2, (w0_le_iff hQ h2).2 h3⟩⟩
  · rintro x y l ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    refine ⟨h4, h2.trans h5, ?_⟩
    rcases h3 with ⟨x', rfl, h | ⟨l', h, h'⟩⟩ | ⟨i, t, rfl, h, h'⟩
    · exact Or.inl ⟨x', rfl, Or.inl h⟩
    · obtain ⟨y', rfl, rfl⟩ : ∃ y', l' = [y'] ∧ y = io y' := by
        cases l' with
        | nil => simp at h
        | cons y' s =>
          simp only [List.map_cons, List.cons.injEq] at h
          exact ⟨y', by simpa using h.2.symm, h.1⟩
      rcases h6 with ⟨y'', h7, h8 | ⟨l'', rfl, h8⟩⟩ | ⟨i, t, h7, -⟩
      · cases io_inj.1 h7
        exact Or.inl ⟨x', rfl, Or.inl (hN.g2 h8 h')⟩
      · cases io_inj.1 h7
        exact Or.inl ⟨x', rfl, Or.inr ⟨l'', rfl, hK.tr1 h' h8⟩⟩
      · exact absurd h7.symm w0_ne
    · right
      rcases h6 with ⟨y', rfl, -⟩ | ⟨j, t', rfl, h7, h8⟩
      · exact absurd (single_lt_single.1 h2) (not_lt.2 (io_lt_w0 i y').le)
      · obtain ⟨t'', h9, h10⟩ := hQ.clo.c2 h h7 (w0_mono.lt_iff_lt.1 (single_lt_single.1 h2))
          ((w0_le_iff hQ h).1 h')
        exact ⟨i, t'', rfl, h9, h8.trans (map_le_on (ev0_mono hQ) (ov_par h7) (ov_par h9) h10)⟩
  · rintro x y z (⟨x', y', rfl, rfl, h⟩ | ⟨x', i, rfl, rfl, h⟩ | ⟨i, j, rfl, rfl, h⟩)
      (⟨x'', z', h1, rfl, h'⟩ | ⟨x'', i', h1, rfl, h'⟩ | ⟨i', j', h1, rfl, h'⟩)
    · cases io_inj.1 h1
      exact Or.inl ⟨_, _, rfl, rfl, hK.tr2 h h'⟩
    · cases io_inj.1 h1
      exact Or.inr (Or.inl ⟨_, _, rfl, rfl, h'.trans hK h⟩)
    · exact absurd h1.symm w0_ne
    · exact absurd h1 w0_ne
    · exact absurd h1 w0_ne
    · cases hi h1
      obtain ⟨a, h2, h3⟩ := h
      have h4 := hQ.clo.c7 h3 h'
      refine Or.inr (Or.inl ⟨_, _, rfl, rfl, ?_⟩)
      rcases h2 with rfl | h2
      exacts [h4, h4.trans hK h2]
    · exact absurd h1 w0_ne
    · exact absurd h1 w0_ne
    · cases hi h1
      exact Or.inr (Or.inr ⟨_, _, rfl, rfl, hQ.clo.c4 h h'⟩)
  · rintro x y z (⟨x', z', rfl, rfl, h⟩ | ⟨x', k, rfl, rfl, h⟩ | ⟨i, k, rfl, rfl, h⟩) ⟨-, h2, h3⟩ hxy
    · refine Or.inl ⟨x', ?_⟩
      rcases h3 with ⟨y', rfl, h4 | ⟨l', h4, h5⟩⟩ | ⟨i, t, rfl, -⟩
      · refine ⟨y', rfl, rfl, hK.mix h (hN.g1 h4 (pt_single.2 (hK.s2 h).2.1) ?_) (io_lt.1 hxy)⟩
        exact single_lt_single.2 (io_lt.1 (single_lt_single.1 h2))
      · have h4 : [z'].map io = l'.map (io (A := A)) := h4
        have h6 := List.map_injective_iff.2 (fun a b h => io_inj.1 h) h4
        subst h6
        exact ⟨y', rfl, rfl, hK.mix h h5 (io_lt.1 hxy)⟩
      · exact absurd (single_lt_single.1 h2) (not_lt.2 (io_lt_w0 i z').le)
    · rcases h3 with ⟨y', rfl, h4 | ⟨l', h4, h5⟩⟩ | ⟨j, t, rfl, h4, h5⟩
      · refine Or.inl ⟨x', y', rfl, rfl, ?_⟩
        have hxy' := io_lt.1 hxy
        obtain ⟨a, h6, h7⟩ := h
        rcases h6 with rfl | h6
        · exact hQ.up h7 h4 hxy'
        · rcases lt_trichotomy y' a with h8 | rfl | h8
          · exact hK.mix h6 (hN.g1 h4 (pt_single.2 (hK.s2 h6).2.1) (single_lt_single.2 h8)) hxy'
          · exact h6
          · exact hK.tr2 h6 (hQ.up h7 h4 h8)
      · exact absurd (le_of_eq h4) not_iq_le_map
      · refine Or.inr (Or.inl ⟨x', j, rfl, rfl, ?_⟩)
        obtain ⟨a, h6, h7⟩ := h
        have h8 := hQ.clo.c8 h7 (w0_mono.lt_iff_lt.1 (single_lt_single.1 h2)) h4
          ((w0_le_iff hQ h4).1 h5)
        rcases h6 with rfl | h6
        exacts [h8, h8.trans hK h6]
    · rcases h3 with ⟨y', rfl, -⟩ | ⟨j, t, rfl, h4, h5⟩
      · exact absurd hxy (not_lt.2 (io_lt_w0 i y').le)
      · exact Or.inr (Or.inr ⟨i, j, rfl, rfl, hQ.clo.c5 h (w0_mono.lt_iff_lt.1 hxy)
          (w0_mono.lt_iff_lt.1 (single_lt_single.1 h2)) h4 ((w0_le_iff hQ h4).1 h5)⟩)

end start

/-! ## What stays true at every stage -/

/-- K is an extension of N by the new points Z -/
structure Inv (N : Str A) (K : Str (A ⊕ₗ ℚ)) (Z : Finset ℚ) : Prop where
  laws : Laws K
  eo : ∀ {x}, io x ∈ K.E ↔ x ∈ N.E
  eq : ∀ {q}, iq q ∈ K.E ↔ q ∈ Z
  a1 : ∀ {x l}, K.R1 (io x) (l.map io) ↔ N.R1 x l
  a2 : ∀ {x y}, K.R2 (io x) (io y) ↔ N.R2 x y
  gd : ∀ {x l}, x ∈ N.G → Pt K.E l → [io x] < l → K.R1 (io x) l
  ng : ∀ {x q t}, K.R1 (io x) (iq q :: t) → x ∈ N.G
  bas : ∃ F : Finset A, ∀ x q, K.R2 (io x) (iq q) →
    ∃ b ∈ F, (b = x ∨ N.R2 x b) ∧ K.R2 (io b) (iq q)
  gE : K.G = io '' N.G

open Classical in
theorem st0_inv {N : Str A} {Q : Tm A} (hN : Gd N) (hQ : Sta N Q) :
    Inv N (st0 N Q) (Finset.univ.image fun i : Fin Q.n => ((i : ℕ) : ℚ)) := by
  have hW : ∀ z ∈ range (w0 (A := A) (n := Q.n)), ∃ q, z = iq q := by
    rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
  refine ⟨st0_laws hN hQ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro x
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨i, h⟩)
      · exact io_inj.1 h ▸ hy
      · exact absurd h w0_ne
    · exact fun h => Or.inl ⟨x, h, rfl⟩
  · intro q
    rw [Finset.mem_image]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨i, h⟩)
      · exact absurd h io_ne_iq
      · exact ⟨i, Finset.mem_univ _, iq_inj.1 h⟩
    · rintro ⟨i, -, rfl⟩; exact Or.inr ⟨i, rfl⟩
  · intro x l
    constructor
    · rintro ⟨h1, h2, ⟨x', h, h' | ⟨l', h', h''⟩⟩ | ⟨i, t, h, -⟩⟩
      · cases io_inj.1 h
        refine hN.g1 h' ?_ (map_io_lt.1 h2)
        rcases pt_cases hW h1 with ⟨m, h3, hm⟩ | ⟨z, hz, s, h3⟩
        · rwa [List.map_injective_iff.2 (fun a b h => io_inj.1 h) h3]
        · obtain ⟨q, rfl⟩ := hW z hz
          exact absurd (h3 ▸ single_le_cons.2 le_rfl) (not_iq_le_map (q := q) (l' := l))
      · cases io_inj.1 h
        rwa [List.map_injective_iff.2 (fun a b h => io_inj.1 h) h']
      · exact absurd h.symm w0_ne
    · intro h
      have := hN.laws.s1 h
      exact ⟨pt_map_io this.2.1, map_io_lt.2 this.2.2, Or.inl ⟨x, rfl, Or.inr ⟨l, rfl, h⟩⟩⟩
  · intro x y
    constructor
    · rintro (⟨x', y', h1, h2, h⟩ | ⟨x', i, -, h, -⟩ | ⟨i, j, h, -⟩)
      · cases io_inj.1 h1; cases io_inj.1 h2; exact h
      · exact absurd h.symm w0_ne
      · exact absurd h.symm w0_ne
    · exact fun h => Or.inl ⟨x, y, rfl, rfl, h⟩
  · exact fun {x l} hx hl h => ⟨hl, h, Or.inl ⟨x, rfl, Or.inl hx⟩⟩
  · rintro x q t ⟨-, -, ⟨x', h, h' | ⟨l', h', -⟩⟩ | ⟨i, t, h, -⟩⟩
    · cases io_inj.1 h; exact h'
    · exact absurd (h' ▸ single_le_cons.2 le_rfl) (not_iq_le_map (q := q) (l' := l'))
    · exact absurd h.symm w0_ne
  · refine ⟨Q.Px.image Prod.fst, ?_⟩
    rintro x q (⟨x', y', -, h, -⟩ | ⟨x', i, h1, h2, b, h3, h4⟩ | ⟨i, j, h, -⟩)
    · exact absurd h.symm io_ne_iq
    · cases io_inj.1 h1
      refine ⟨b, Finset.mem_image.2 ⟨_, h4, rfl⟩, h3, ?_⟩
      rw [h2]
      exact Or.inr (Or.inl ⟨b, i, rfl, rfl, b, Or.inl rfl, h4⟩)
    · exact absurd h.symm w0_ne

end LogicUnity.CrossRepo.RoadFree
