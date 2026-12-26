-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadFreeExtLaws; 323 of 387 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import Mathlib

/-! # RoadFreeExtLaws

42 of the 42 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadFree:
`lt_single`, `single_le`, `single_le_cons`, `single_le_single`, `single_lt_single`, `map_lt_on`, `map_le_on`,
`map_lt_iff`, `map_le_iff`, `Pt`, `Pt.mono`, `pt_single`, `Pt.le_head`, `Pt.lt_of_lt_single`, `Pt.map`, `Str`,
`Laws`, `Tm`, `il`, `ir` and 19 more.
-/

namespace LogicUnity.CrossRepo.RoadFree

open Set

variable {A B C : Type*} [LinearOrder A] [LinearOrder B] [LinearOrder C]

/-! ## Lists as sums -/

theorem lt_single {l : List A} {e : A} : l < [e] ↔ ∀ h t, l = h :: t → h < e := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [List.cons_lt_cons_iff]
    constructor
    · rintro (h | ⟨-, h⟩) b t hb
      · cases hb; exact h
      · exact absurd h (List.not_lt_nil _)
    · intro h; exact Or.inl (h a l rfl)

theorem single_le {l : List A} {e : A} : [e] ≤ l ↔ ∃ h t, l = h :: t ∧ e ≤ h := by
  rw [← not_lt, lt_single]; push Not; rfl

theorem single_le_cons {a e : A} {l : List A} : [e] ≤ a :: l ↔ e ≤ a := by
  rw [single_le]; constructor
  · rintro ⟨h, t, e1, h1⟩; cases e1; exact h1
  · exact fun h => ⟨a, l, rfl, h⟩

theorem single_le_single {a e : A} : [e] ≤ [a] ↔ e ≤ a := single_le_cons

theorem single_lt_single {a e : A} : [e] < [a] ↔ e < a := by
  rw [← not_le, single_le_single, not_le]

/-- a map that is strictly increasing on a set is so on lists over it -/
theorem map_lt_on {f : A → B} {s : Set A} (hf : ∀ x ∈ s, ∀ y ∈ s, x < y → f x < f y) :
    ∀ {l l' : List A}, (∀ e ∈ l, e ∈ s) → (∀ e ∈ l', e ∈ s) → l < l' → l.map f < l'.map f
  | [], [], _, _, h => absurd h (lt_irrefl _)
  | [], _ :: _, _, _, _ => List.nil_lt_cons _ _
  | _ :: _, [], _, _, h => absurd h (List.not_lt_nil _)
  | a :: l, b :: l', h1, h2, h0 => by
    rw [List.map_cons, List.map_cons, List.cons_lt_cons_iff]
    rcases List.cons_lt_cons_iff.1 h0 with h | ⟨rfl, h⟩
    · exact Or.inl (hf a (h1 a (by simp)) b (h2 b (by simp)) h)
    · exact Or.inr ⟨rfl, map_lt_on hf (fun e he => h1 e (by simp [he]))
        (fun e he => h2 e (by simp [he])) h⟩

theorem map_le_on {f : A → B} {s : Set A} (hf : ∀ x ∈ s, ∀ y ∈ s, x < y → f x < f y)
    {l l' : List A} (h1 : ∀ e ∈ l, e ∈ s) (h2 : ∀ e ∈ l', e ∈ s) (h : l ≤ l') :
    l.map f ≤ l'.map f := by
  rcases h.lt_or_eq with h | rfl
  · exact (map_lt_on hf h1 h2 h).le
  · exact le_rfl

theorem map_lt_iff {f : A → B} {s : Set A} (hf : ∀ x ∈ s, ∀ y ∈ s, x < y → f x < f y)
    {l l' : List A} (h1 : ∀ e ∈ l, e ∈ s) (h2 : ∀ e ∈ l', e ∈ s) :
    l.map f < l'.map f ↔ l < l' :=
  ⟨fun h => by by_contra h'; exact absurd h (not_lt.2 (map_le_on hf h2 h1 (not_lt.1 h'))),
    map_lt_on hf h1 h2⟩

theorem map_le_iff {f : A → B} {s : Set A} (hf : ∀ x ∈ s, ∀ y ∈ s, x < y → f x < f y)
    {l l' : List A} (h1 : ∀ e ∈ l, e ∈ s) (h2 : ∀ e ∈ l', e ∈ s) :
    l.map f ≤ l'.map f ↔ l ≤ l' := by
  rw [← not_lt, ← not_lt, map_lt_iff hf h2 h1]

/-- non-increasing lists over E -/
def Pt (E : Set A) (l : List A) : Prop := (∀ e ∈ l, e ∈ E) ∧ l.Pairwise (· ≥ ·)

theorem Pt.mono {E E' : Set A} (h : E ⊆ E') {l : List A} (hl : Pt E l) : Pt E' l :=
  ⟨fun e he => h (hl.1 e he), hl.2⟩

theorem pt_single {E : Set A} {e : A} : Pt E [e] ↔ e ∈ E := by simp [Pt]

theorem Pt.le_head {E : Set A} {h : A} {t : List A} (hl : Pt E (h :: t)) : ∀ e ∈ h :: t, e ≤ h := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · exact le_rfl
  · exact (List.pairwise_cons.1 hl.2).1 e he

theorem Pt.lt_of_lt_single {E : Set A} {l : List A} (hl : Pt E l) {d : A} (h : l < [d]) :
    ∀ e ∈ l, e < d := by
  cases l with
  | nil => simp
  | cons a l => exact fun e he => (hl.le_head e he).trans_lt (lt_single.1 h a l rfl)

theorem Pt.map {E : Set A} {E' : Set B} {f : A → B} {l : List A} (hl : Pt E l)
    (hf : ∀ x ∈ E, ∀ y ∈ E, x < y → f x < f y) (hm : ∀ x ∈ E, f x ∈ E') : Pt E' (l.map f) := by
  refine ⟨fun e he => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    exact hm x (hl.1 x hx)
  · rw [List.pairwise_map]
    refine hl.2.imp_of_mem fun {a b} ha hb h => ?_
    rcases (show b ≤ a from h).lt_or_eq with h | h
    · exact (hf b (hl.1 b hb) a (hl.1 a ha) h).le
    · rw [h]

/-! ## Structures -/

/-- Indecomposables E, relation 1 from an indecomposable to a later sum, relation 2 between
indecomposables, and good points. All relations are the proper ones. -/
@[ext] structure Str (A : Type*) where
  E : Set A
  R1 : A → List A → Prop
  R2 : A → A → Prop
  G : Set A

/-- the laws of Carlson's Definition 5.6 -/
structure Laws (K : Str A) : Prop where
  s1 : ∀ {x l}, K.R1 x l → x ∈ K.E ∧ Pt K.E l ∧ [x] < l
  s2 : ∀ {x y}, K.R2 x y → x ∈ K.E ∧ y ∈ K.E ∧ x < y
  btw : ∀ {x l t}, K.R1 x t → Pt K.E l → [x] < l → l ≤ t → K.R1 x l
  sub : ∀ {x y}, K.R2 x y → K.R1 x [y]
  tr1 : ∀ {x y l}, K.R1 x [y] → K.R1 y l → K.R1 x l
  tr2 : ∀ {x y z}, K.R2 x y → K.R2 y z → K.R2 x z
  mix : ∀ {x y z}, K.R2 x z → K.R1 y [z] → x < y → K.R2 x y

/-! ## Templates: finite patterns over parameters -/

/-- n new points; required relations 1 between new points (targets are sums that may use
parameters), relations 2 between new points, relations 2 from parameters. Relations 1 from
parameters are not listed: they follow from betweenness. -/
structure Tm (A : Type*) where
  n : ℕ
  P1 : Finset (Fin n × List (A ⊕ₗ Fin n))
  P2 : Finset (Fin n × Fin n)
  Px : Finset (A × Fin n)

abbrev il {n : ℕ} (x : A) : A ⊕ₗ Fin n := toLex (Sum.inl x)

abbrev ir {n : ℕ} (i : Fin n) : A ⊕ₗ Fin n := toLex (Sum.inr i)

/-- evaluation of parameters by φ and of new points by g -/
def ev {n : ℕ} (φ : A → C) (g : Fin n → C) (z : A ⊕ₗ Fin n) : C := Sum.elim φ g (ofLex z)

@[simp] theorem ev_il {n : ℕ} (φ : A → C) (g : Fin n → C) (x : A) : ev φ g (il x) = φ x := rfl

@[simp] theorem ev_ir {n : ℕ} (φ : A → C) (g : Fin n → C) (i : Fin n) : ev φ g (ir i) = g i := rfl

/-- the parameters of a template -/
def Tm.Par (P : Tm A) (x : A) : Prop := (∃ i, (x, i) ∈ P.Px) ∨ ∃ i t, (i, t) ∈ P.P1 ∧ il x ∈ t

/-- lists over parameters in X and new points -/
def Ov {n : ℕ} (X : Set A) : Set (A ⊕ₗ Fin n) := {z | ∀ x, z = il x → x ∈ X}

theorem ev_mono {n : ℕ} {φ : A → C} {g : Fin n → C} {X : Set A} (hg : StrictMono g)
    (hφ : ∀ x ∈ X, ∀ y ∈ X, x < y → φ x < φ y) (hX : ∀ x ∈ X, ∀ i, φ x < g i) :
    ∀ x ∈ Ov (n := n) X, ∀ y ∈ Ov (n := n) X, x < y → ev φ g x < ev φ g y := by
  intro x hx y hy h
  induction x using Lex.rec with | _ x =>
  induction y using Lex.rec with | _ y =>
  rcases x with x | i <;> rcases y with y | j
  · exact hφ x (hx x rfl) y (hy y rfl) (Sum.Lex.inl_lt_inl_iff.1 h)
  · exact hX x (hx x rfl) j
  · exact absurd h Sum.Lex.not_inr_lt_inl
  · exact hg (Sum.Lex.inr_lt_inr_iff.1 h)

/-- P is realized by g, with parameters read through φ -/
structure Rea (S : Str C) (P : Tm A) (φ : A → C) (g : Fin P.n → C) : Prop where
  mono : StrictMono g
  mem : ∀ i, g i ∈ S.E
  r1 : ∀ i t, (i, t) ∈ P.P1 → S.R1 (g i) (t.map (ev φ g))
  r2 : ∀ i j, (i, j) ∈ P.P2 → S.R2 (g i) (g j)
  rx : ∀ x i, (x, i) ∈ P.Px → S.R2 (φ x) (g i)

/-- x is related (2, or equal) to a listed source of i -/
def Via (K : Str A) (P : Tm A) (x : A) (i : Fin P.n) : Prop :=
  ∃ x', (x' = x ∨ K.R2 x x') ∧ (x', i) ∈ P.Px

/-- the template satisfies the laws itself -/
structure Clo (K : Str A) (P : Tm A) : Prop where
  par : ∀ x, P.Par x → x ∈ K.E
  c1 : ∀ {i t}, (i, t) ∈ P.P1 → t.Pairwise (· ≥ ·) ∧ [ir i] < t
  c2 : ∀ {i j t t'}, (i, t) ∈ P.P1 → (j, t') ∈ P.P1 → i < j → [ir j] ≤ t →
    ∃ t'', (i, t'') ∈ P.P1 ∧ t' ≤ t''
  c3 : ∀ {i j}, (i, j) ∈ P.P2 → i < j ∧ ∃ t, (i, t) ∈ P.P1 ∧ [ir j] ≤ t
  c4 : ∀ {i j k}, (i, j) ∈ P.P2 → (j, k) ∈ P.P2 → (i, k) ∈ P.P2
  c5 : ∀ {i j k t}, (i, k) ∈ P.P2 → i < j → j < k → (j, t) ∈ P.P1 → [ir k] ≤ t → (i, j) ∈ P.P2
  c7 : ∀ {x i j}, (x, i) ∈ P.Px → (i, j) ∈ P.P2 → Via K P x j
  c8 : ∀ {x i j t}, (x, j) ∈ P.Px → i < j → (i, t) ∈ P.P1 → [ir j] ≤ t → Via K P x i

/-- the template may be put directly below d, with the points in μ related (1) to d -/
structure Fit (K : Str A) (d : A) (P : Tm A) (μ : Finset (Fin P.n)) : Prop where
  hd : d ∈ K.E
  lt : ∀ x, P.Par x → x < d
  f6 : ∀ {x i}, (x, i) ∈ P.Px → K.R2 x d
  f9 : ∀ {i j t}, i ∈ μ → j < i → (j, t) ∈ P.P1 → [ir i] ≤ t → j ∈ μ
  f10 : ∀ {i x}, i ∈ μ → K.R2 x d → Via K P x i
  f5 : ∀ {i j k}, (i, k) ∈ P.P2 → i < j → j < k → j ∈ μ → (i, j) ∈ P.P2

/-- the places w are directly below d -/
structure Pos (K : Str A) (d : A) {n : ℕ} (w : Fin n → A) : Prop where
  mono : StrictMono w
  lt : ∀ i, w i < d
  gt : ∀ e ∈ K.E, e < d → ∀ i, e < w i

/-- insertion of a template directly below d, with the least relations -/
def ins (K : Str A) (d : A) (P : Tm A) (μ : Finset (Fin P.n)) (w : Fin P.n → A) : Str A where
  E := K.E ∪ range w
  R1 x l := Pt (K.E ∪ range w) l ∧ [x] < l ∧ ((x ∈ K.E ∧ ∃ t, K.R1 x t ∧ l ≤ t) ∨
    ∃ i, x = w i ∧ ((∃ t, (i, t) ∈ P.P1 ∧ l ≤ t.map (ev id w)) ∨
      (i ∈ μ ∧ (l ≤ [d] ∨ ∃ t, K.R1 d t ∧ l ≤ t))))
  R2 x y := K.R2 x y ∨ (∃ i, y = w i ∧ Via K P x i) ∨ ∃ i j, x = w i ∧ y = w j ∧ (i, j) ∈ P.P2
  G := K.G

section ins

variable {K : Str A} {d : A} {P : Tm A} {μ : Finset (Fin P.n)} {w : Fin P.n → A}

theorem Pos.nmem {n : ℕ} {w : Fin n → A} (hw : Pos K d w) (i : Fin n) : w i ∉ K.E :=
  fun h => lt_irrefl _ (hw.gt _ h (hw.lt i) i)

theorem Pos.ge {n : ℕ} {w : Fin n → A} (hw : Pos K d w) {e : A} (he : e ∈ K.E) {i : Fin n} (h : w i ≤ e) : d ≤ e := by
  by_contra h'
  exact absurd (hw.gt e he (not_le.1 h') i) (not_lt.2 h)

theorem Via.dd (hK : Laws K) (hF : Fit K d P μ) {x : A} {i : Fin P.n} (h : Via K P x i) :
    K.R2 x d := by
  obtain ⟨x', h | h, h'⟩ := h
  · exact h ▸ hF.f6 h'
  · exact hK.tr2 h (hF.f6 h')

theorem Via.trans (hK : Laws K) {x y : A} {i : Fin P.n} (h : K.R2 x y) (h' : Via K P y i) :
    Via K P x i := by
  obtain ⟨x', h1 | h1, h2⟩ := h'
  · exact ⟨x', Or.inr (h1 ▸ h), h2⟩
  · exact ⟨x', Or.inr (hK.tr2 h h1), h2⟩

theorem ov_par {i t} (h : (i, t) ∈ P.P1) : ∀ e ∈ t, e ∈ Ov (n := P.n) {x | P.Par x} := by
  rintro e he x rfl
  exact Or.inr ⟨i, t, h, he⟩

theorem ov_ir {X : Set A} {n : ℕ} (j : Fin n) : ∀ e ∈ [ir j], e ∈ Ov (n := n) X := by
  intro e he x hx
  rw [List.mem_singleton] at he
  subst he
  simp at hx

theorem evw_mono (hP : Clo K P) (hF : Fit K d P μ) (hw : Pos K d w) :
    ∀ x ∈ Ov (n := P.n) {x | P.Par x}, ∀ y ∈ Ov (n := P.n) {x | P.Par x}, x < y →
      ev id w x < ev id w y :=
  ev_mono hw.mono (fun _ _ _ _ h => h) fun x hx i => hw.gt x (hP.par x hx) (hF.lt x hx) i

theorem target_lt (hF : Fit K d P μ) (hw : Pos K d w) {i t} (h : (i, t) ∈ P.P1) :
    t.map (ev id w) < [d] := by
  rw [lt_single]
  rintro b s hb
  cases t with
  | nil => simp at hb
  | cons z t =>
    simp only [List.map_cons, List.cons.injEq] at hb
    rw [← hb.1]
    have hz := ov_par h z (by simp)
    induction z using Lex.rec with | _ z =>
    rcases z with x | j
    · exact hF.lt x (hz x rfl)
    · exact hw.lt j

theorem ir_le_iff (hP : Clo K P) (hF : Fit K d P μ) (hw : Pos K d w) {i j t}
    (h : (i, t) ∈ P.P1) : [w j] ≤ t.map (ev id w) ↔ [ir j] ≤ t :=
  map_le_iff (l := [ir j]) (evw_mono hP hF hw) (ov_ir j) (ov_par h)

theorem ins_laws (hK : Laws K) (hP : Clo K P) (hF : Fit K d P μ) (hw : Pos K d w) :
    Laws (ins K d P μ w) := by
  have hge : ∀ {t} {i : Fin P.n}, Pt K.E t → [w i] ≤ t → [d] ≤ t := by
    intro t i ht h
    obtain ⟨a, s, rfl, h1⟩ := single_le.1 h
    exact single_le_cons.2 (hw.ge (ht.1 a (by simp)) h1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x l ⟨h1, h2, h3⟩
    refine ⟨?_, h1, h2⟩
    rcases h3 with h | ⟨i, rfl, -⟩
    exacts [Or.inl h.1, Or.inr ⟨i, rfl⟩]
  · rintro x y (h | ⟨i, rfl, h⟩ | ⟨i, j, rfl, rfl, h⟩)
    · have := hK.s2 h
      exact ⟨Or.inl this.1, Or.inl this.2.1, this.2.2⟩
    · have := hK.s2 (h.dd hK hF)
      exact ⟨Or.inl this.1, Or.inr ⟨i, rfl⟩, hw.gt x this.1 this.2.2 i⟩
    · exact ⟨Or.inr ⟨i, rfl⟩, Or.inr ⟨j, rfl⟩, hw.mono (hP.c3 h).1⟩
  · rintro x l t ⟨-, -, h⟩ hl hx hlt
    refine ⟨hl, hx, ?_⟩
    rcases h with ⟨h, t', h1, h2⟩ | ⟨i, rfl, ⟨t', h1, h2⟩ | ⟨h, h1 | ⟨t', h1, h2⟩⟩⟩
    · exact Or.inl ⟨h, t', h1, hlt.trans h2⟩
    · exact Or.inr ⟨i, rfl, Or.inl ⟨t', h1, hlt.trans h2⟩⟩
    · exact Or.inr ⟨i, rfl, Or.inr ⟨h, Or.inl (hlt.trans h1)⟩⟩
    · exact Or.inr ⟨i, rfl, Or.inr ⟨h, Or.inr ⟨t', h1, hlt.trans h2⟩⟩⟩
  · rintro x y (h | ⟨i, rfl, h⟩ | ⟨i, j, rfl, rfl, h⟩)
    · have := hK.s2 h
      exact ⟨pt_single.2 (Or.inl this.2.1), single_lt_single.2 this.2.2,
        Or.inl ⟨this.1, _, hK.sub h, le_rfl⟩⟩
    · have := hK.s2 (h.dd hK hF)
      exact ⟨pt_single.2 (Or.inr ⟨i, rfl⟩), single_lt_single.2 (hw.gt x this.1 this.2.2 i),
        Or.inl ⟨this.1, _, hK.sub (h.dd hK hF), single_le_single.2 (hw.lt i).le⟩⟩
    · obtain ⟨h1, t, h2, h3⟩ := hP.c3 h
      exact ⟨pt_single.2 (Or.inr ⟨j, rfl⟩), single_lt_single.2 (hw.mono h1),
        Or.inr ⟨i, rfl, Or.inl ⟨t, h2, (ir_le_iff hP hF hw h2).2 h3⟩⟩⟩
  · rintro x y l ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    refine ⟨h4, h2.trans h5, ?_⟩
    have hxy := single_lt_single.1 h2
    rcases h3 with ⟨hx, t, h7, h8⟩ | ⟨i, rfl, h7⟩
    · refine Or.inl ⟨hx, ?_⟩
      rcases h6 with ⟨hy, t', h9, h10⟩ | ⟨i, rfl, h9⟩
      · exact ⟨t', hK.tr1 (hK.btw h7 (pt_single.2 hy) h2 h8) h9, h10⟩
      · have hd := hK.btw h7 (pt_single.2 hF.hd) (single_lt_single.2 (hxy.trans (hw.lt i)))
          (hge (hK.s1 h7).2.1 h8)
        rcases h9 with ⟨t', h9, h10⟩ | ⟨-, h9 | ⟨t', h9, h10⟩⟩
        · exact ⟨_, hd, h10.trans (target_lt hF hw h9).le⟩
        · exact ⟨_, hd, h9⟩
        · exact ⟨t', hK.tr1 hd h9, h10⟩
    · refine Or.inr ⟨i, rfl, ?_⟩
      rcases h6 with ⟨hy, t', h9, h10⟩ | ⟨j, rfl, h9⟩
      · have hdy := hw.ge hy hxy.le
        rcases h7 with ⟨t, h7, h8⟩ | ⟨hi, h7⟩
        · exact absurd (single_lt_single.1 (h8.trans_lt (target_lt hF hw h7))) (not_lt.2 hdy)
        · refine Or.inr ⟨hi, Or.inr ⟨t', ?_, h10⟩⟩
          rcases hdy.eq_or_lt with rfl | hdy'
          · exact h9
          · rcases h7 with h7 | ⟨t, h7, h8⟩
            · exact absurd (single_le_single.1 h7) (not_le.2 hdy')
            · exact hK.tr1 (hK.btw h7 (pt_single.2 hy) (single_lt_single.2 hdy') h8) h9
      · have hij : i < j := hw.mono.lt_iff_lt.1 hxy
        rcases h7 with ⟨t, h7, h8⟩ | ⟨hi, -⟩
        · have h8' := (ir_le_iff hP hF hw h7).1 h8
          rcases h9 with ⟨t', h9, h10⟩ | ⟨hj, h9⟩
          · obtain ⟨t'', h11, h12⟩ := hP.c2 h7 h9 hij h8'
            exact Or.inl ⟨t'', h11, h10.trans
              (map_le_on (evw_mono hP hF hw) (ov_par h9) (ov_par h11) h12)⟩
          · exact Or.inr ⟨hF.f9 hj hij h7 h8', h9⟩
        · rcases h9 with ⟨t', h9, h10⟩ | ⟨hj, h9⟩
          · exact Or.inr ⟨hi, Or.inl (h10.trans (target_lt hF hw h9).le)⟩
          · exact Or.inr ⟨hi, h9⟩
  · rintro x y z (h | ⟨i, rfl, h⟩ | ⟨i, j, rfl, rfl, h⟩) (h' | ⟨i', h1, h'⟩ | ⟨i', j', h1, rfl, h'⟩)
    · exact Or.inl (hK.tr2 h h')
    · exact Or.inr (Or.inl ⟨i', h1, h'.trans hK h⟩)
    · exact absurd (h1 ▸ (hK.s2 h).2.1) (hw.nmem i')
    · exact absurd (hK.s2 h').1 (hw.nmem i)
    · exact absurd (hK.s2 (h'.dd hK hF)).1 (hw.nmem i)
    · cases hw.mono.injective h1
      obtain ⟨x', h2, h3⟩ := h
      have h4 := hP.c7 h3 h'
      rcases h2 with rfl | h2
      · exact Or.inr (Or.inl ⟨j', rfl, h4⟩)
      · exact Or.inr (Or.inl ⟨j', rfl, h4.trans hK h2⟩)
    · exact absurd (hK.s2 h').1 (hw.nmem j)
    · exact absurd (hK.s2 (h'.dd hK hF)).1 (hw.nmem j)
    · cases hw.mono.injective h1
      exact Or.inr (Or.inr ⟨i, j', rfl, rfl, hP.c4 h h'⟩)
  · rintro x y z h ⟨-, h2, h3⟩ hxy
    have hyz := single_lt_single.1 h2
    rcases h with h | ⟨k, rfl, h⟩ | ⟨i, k, rfl, rfl, h⟩
    · obtain ⟨hx, hz, -⟩ := hK.s2 h
      rcases h3 with ⟨hy, t, h4, h5⟩ | ⟨j, rfl, h4⟩
      · exact Or.inl (hK.mix h (hK.btw h4 (pt_single.2 hz) h2 h5) hxy)
      · have hdz := hw.ge hz hyz.le
        rcases h4 with ⟨t, h4, h5⟩ | ⟨hj, h4⟩
        · exact absurd (single_lt_single.1 (h5.trans_lt (target_lt hF hw h4))) (not_lt.2 hdz)
        · refine Or.inr (Or.inl ⟨j, rfl, hF.f10 hj ?_⟩)
          rcases hdz.eq_or_lt with rfl | hdz'
          · exact h
          · rcases h4 with h4 | ⟨t, h4, h5⟩
            · exact absurd (single_le_single.1 h4) (not_le.2 hdz')
            · exact hK.mix h (hK.btw h4 (pt_single.2 hz) (single_lt_single.2 hdz') h5)
                (hxy.trans (hw.lt j))
    · rcases h3 with ⟨hy, t, h4, h5⟩ | ⟨j, rfl, h4⟩
      · exact Or.inl (hK.mix (h.dd hK hF) (hK.btw h4 (pt_single.2 hF.hd)
          (single_lt_single.2 (hyz.trans (hw.lt k))) (hge (hK.s1 h4).2.1 h5)) hxy)
      · have hjk : j < k := hw.mono.lt_iff_lt.1 hyz
        refine Or.inr (Or.inl ⟨j, rfl, ?_⟩)
        rcases h4 with ⟨t, h4, h5⟩ | ⟨hj, -⟩
        · obtain ⟨x', h6, h7⟩ := h
          have h8 := hP.c8 h7 hjk h4 ((ir_le_iff hP hF hw h4).1 h5)
          rcases h6 with rfl | h6
          · exact h8
          · exact h8.trans hK h6
        · exact hF.f10 hj (h.dd hK hF)
    · rcases h3 with ⟨hy, -⟩ | ⟨j, rfl, h4⟩
      · exact absurd (hw.gt y hy (hyz.trans (hw.lt k)) i) (not_lt.2 hxy.le)
      · have hij := hw.mono.lt_iff_lt.1 hxy
        have hjk := hw.mono.lt_iff_lt.1 hyz
        refine Or.inr (Or.inr ⟨i, j, rfl, rfl, ?_⟩)
        rcases h4 with ⟨t, h4, h5⟩ | ⟨hj, -⟩
        · exact hP.c5 h hij hjk h4 ((ir_le_iff hP hF hw h4).1 h5)
        · exact hF.f5 h hij hjk hj

end ins

end LogicUnity.CrossRepo.RoadFree
