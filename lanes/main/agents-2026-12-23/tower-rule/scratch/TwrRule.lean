import TwrHeight

/-!
# The rule on finite diagrams for the towered action

* `Piece n`: a finite pattern without a chain of n+2 points in the relation R₂. `Piece.lab_block`: its least copy lies below `block n`.
* `Tower n X`: a diagram over the linear order X: a piece `low`, and a piece `block x` for each x in X.
* `Tower.map e`: **the rule**: the piece of x becomes the piece of e(x), a point outside the range of e gets the empty piece.
  No ordinal occurs in it. `Tower.map_id`, `Tower.map_comp`: it is a functor.
* `pict D S`: the finite pattern of the diagram on the marks x ∈ S: the points of `low`, for each x ∈ S the mark x and the points of its
  piece, and at the end a chain of n+2 points in the relation R₂. The relations are given by cases (`one`, `two`).
* `pict_isPattern`: it is a pattern and occurs below C, for every X. `one_map`, `two_map`: the rule keeps both relations.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open Alexander313.Carlson Ordinal

universe u v w

open Chain

namespace Twr

/-! ### Pieces -/

/-- A finite pattern without a chain of n+2 points in the relation R₂. -/
@[ext] structure Piece (n : ℕ) where
  P : Str ℚ
  pat : P.IsPattern
  low : Low (n+1) P

namespace Piece
variable {n : ℕ} (A : Piece n)

/-- The least copy. -/
noncomputable def lab : ℚ → Ordinal.{0} := (exists_minimal_copy_in_core A.P A.pat).choose

theorem lab_iso : Str.IsIso A.P (Str.ofOrdinals (A.P.U.image A.lab)) A.lab :=
  (exists_minimal_copy_in_core A.P A.pat).choose_spec.1

theorem lab_least {g : ℚ → Ordinal.{0}} (h : A.P.CoveringR g) {q : ℚ} (m : q ∈ A.P.U) : A.lab q ≤ g q :=
  (exists_minimal_copy_in_core A.P A.pat).choose_spec.2.2 g h q m

variable {A}

theorem lab_lt {p q : ℚ} (hp : p ∈ A.P.U) (hq : q ∈ A.P.U) (l : p < q) : A.lab p < A.lab q := A.lab_iso.2.1 p hp q hq l

theorem lab_one {p q : ℚ} (hp : p ∈ A.P.U) (hq : q ∈ A.P.U) : A.P.r₁ p q ↔ R1 (A.lab p) (A.lab q) := (A.lab_iso.2.2 p hp q hq).1
theorem lab_two {p q : ℚ} (hp : p ∈ A.P.U) (hq : q ∈ A.P.U) : A.P.r₂ p q ↔ R2 (A.lab p) (A.lab q) := (A.lab_iso.2.2 p hp q hq).2

/-- **The least copy of a piece lies below `block n`.** -/
theorem lab_block {q : ℚ} (m : q ∈ A.P.U) : A.lab q < block n :=
  (low_iff n A.P A.pat A.lab_iso fun _ h _ m => A.lab_least h m).mpr A.low q m

end Piece

/-- Adding 1 on the left changes no relation. -/
theorem one_add_rel (a b : Ordinal.{0}) : (R1 (1+a) (1+b) ↔ R1 a b) ∧ (R2 (1+a) (1+b) ↔ R2 a b) := by
  rw [one_add_shift,one_add_shift]
  exact shift_rel free_zero (fun _ _ h => Nat.add_lt_add_right h 1) a b

theorem one_add_block {n : ℕ} {a : Ordinal.{0}} (h : a < block n) : 1 + a < block n := by
  classical
  rcases lt_or_ge a ω with l|l
  · obtain ⟨f,k₁,k₂,k₃,-,-⟩ := R1_copy' (block_one n) {a,block n} (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact h.trans (block_lt_tip n)
      · rw [Finset.mem_singleton.mp hz]; exact block_lt_tip n)
    have ma : a ∈ ({a,block n} : Finset Ordinal.{0}) := Finset.mem_insert_self _ _
    have mb : block n ∈ ({a,block n} : Finset Ordinal.{0}) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have := k₃ _ ma _ mb h
    rw [k₂ _ ma h] at this
    have q := (Order.succ_le_of_lt this).trans_lt (k₁ _ mb)
    obtain ⟨m,rfl⟩ := lt_omega0.mp l
    have e : (1 : Ordinal.{0}) + m = Order.succ (m : Ordinal.{0}) := by rw [Order.succ_eq_add_one]; exact_mod_cast Nat.add_comm 1 m
    rwa [e]
  · rwa [one_add_of_omega0_le l]

/-! ### The chain at the end -/

/-- A chain of n+2 points in the relation R₂. -/
def line (n : ℕ) : Str ℚ := ⟨(Finset.range (n+2)).image Nat.cast,fun x y => x ≤ y,fun x y => x ≤ y⟩

theorem line_pat (n : ℕ) : (line n).IsPattern := ⟨fun _ _ _ _ h => h,fun _ _ _ _ h => h,fun _ _ => le_rfl,fun _ _ => le_rfl,
  fun _ _ _ _ _ _ h k => le_trans h k,fun _ _ _ _ _ _ h k => le_trans h k,fun _ _ _ _ _ _ h _ _ => h,fun _ _ _ _ _ _ h _ _ _ => h⟩

theorem line_mem {n : ℕ} (i : Fin (n+2)) : ((i : ℕ) : ℚ) ∈ (line n).U := Finset.mem_image_of_mem _ (Finset.mem_range.mpr i.2)

/-- Its least copy. -/
noncomputable def ends (n : ℕ) (i : Fin (n+2)) : Ordinal.{0} := (exists_minimal_copy_in_core (line n) (line_pat n)).choose ((i : ℕ) : ℚ)

theorem ends_mono (n : ℕ) : StrictMono (ends n) := fun i j l =>
  (exists_minimal_copy_in_core (line n) (line_pat n)).choose_spec.1.2.1 _ (line_mem i) _ (line_mem j) (by exact_mod_cast l)

theorem ends_two {n : ℕ} {i j : Fin (n+2)} (l : i ≤ j) : R2 (ends n i) (ends n j) :=
  ((exists_minimal_copy_in_core (line n) (line_pat n)).choose_spec.1.2.2 _ (line_mem i) _ (line_mem j)).2.mp (by
    change ((i : ℕ) : ℚ) ≤ ((j : ℕ) : ℚ); exact_mod_cast l)

theorem ends_least {n : ℕ} {c : Fin (n+2) → Ordinal.{0}} (m : StrictMono c) (t : ∀ i j, i ≤ j → R2 (c i) (c j)) (i : Fin (n+2)) :
    ends n i ≤ c i := by
  let g : ℚ → Ordinal.{0} := fun q => if e : ∃ i : Fin (n+2), ((i : ℕ) : ℚ) = q then c e.choose else 0
  have hg (i : Fin (n+2)) : g ((i : ℕ) : ℚ) = c i := by
    have e : ∃ j : Fin (n+2), ((j : ℕ) : ℚ) = ((i : ℕ) : ℚ) := ⟨i,rfl⟩
    rw [show g ((i : ℕ) : ℚ) = c e.choose from dif_pos e]
    exact congrArg c (Fin.ext (by exact_mod_cast e.choose_spec))
  have ex {q} (h : q ∈ (line n).U) : ∃ i : Fin (n+2), ((i : ℕ) : ℚ) = q := by
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h; exact ⟨⟨i,Finset.mem_range.mp hi⟩,e⟩
  have := (exists_minimal_copy_in_core (line n) (line_pat n)).choose_spec.2.2 g (by
    refine ⟨?_,?_,?_⟩ <;> intro p hp q hq r <;> obtain ⟨i,rfl⟩ := ex hp <;> obtain ⟨j,rfl⟩ := ex hq <;> rw [hg,hg]
    · exact m (by exact_mod_cast r)
    · exact R2_R1 (t i j (by have r : ((i : ℕ) : ℚ) ≤ ((j : ℕ) : ℚ) := r; exact_mod_cast r))
    · exact t i j (by have r : ((i : ℕ) : ℚ) ≤ ((j : ℕ) : ℚ) := r; exact_mod_cast r)) _ (line_mem i)
  rwa [hg] at this

theorem ends_last (n : ℕ) : ends n (Fin.last _) = tip n := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨c,hc,e,-,-⟩ := tip_seq n
    rw [← e]
    refine ends_least (c := fun i => c i) (fun i j l => (hc i j l (Nat.lt_succ_iff.mp j.2)).1) (fun i j l => ?_) (Fin.last _)
    rcases l.lt_or_eq with l|rfl
    · exact (hc i j l (Nat.lt_succ_iff.mp j.2)).2
    · exact R2_refl _
  · by_contra t
    refine tip_least n ⟨Finset.univ.image (ends n),?_,?_,?_⟩
    · rw [Finset.card_image_of_injective _ (ends_mono n).injective,Finset.card_univ,Fintype.card_fin]
    · intro y hy
      obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hy
      exact ((ends_mono n).monotone (Fin.le_last i)).trans_lt (not_le.mp t)
    · intro x hx y hy l
      obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hy
      exact ends_two ((ends_mono n).le_iff_le.mp l)

theorem ends_le {n : ℕ} (i : Fin (n+2)) : ends n i ≤ tip n := ends_last n ▸ (ends_mono n).monotone (Fin.le_last i)

/-- The chain begins behind all marks. -/
theorem post_ends {n : ℕ} (k : ℕ) (i : Fin (n+2)) : post n k < ends n i := by
  by_contra t
  exact post_wall n k _ (not_lt.mp t) _ (post_lt n k) (ends_last n ▸ ends_two (Fin.le_last i))

/-! ### Diagrams and the rule -/

/-- The empty piece. -/
def bare (n : ℕ) : Piece n where
  P := ⟨∅,fun _ _ => False,fun _ _ => False⟩
  pat := by constructor <;> simp
  low := fun Y hY _ => by rw [Finset.subset_empty.mp hY]; simp

/-- A diagram over X. -/
@[ext] structure Tower (n : ℕ) (X : Type u) where
  low : Piece n
  block : X → Piece n

section
variable {n : ℕ} {X : Type u} {Y : Type v} {Z : Type w} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]

open Classical in
/-- **The rule**: the piece of x becomes the piece of e(x), all other pieces are empty. -/
noncomputable def Tower.map (e : X ↪o Y) (D : Tower n X) : Tower n Y :=
  ⟨D.low,fun y => if h : ∃ x, e x = y then D.block h.choose else bare n⟩

theorem Tower.map_block (e : X ↪o Y) (D : Tower n X) (x : X) : (D.map e).block (e x) = D.block x := by
  have h : ∃ z, e z = e x := ⟨x,rfl⟩
  exact (dif_pos h).trans (congrArg D.block (e.injective h.choose_spec))

theorem Tower.map_off (e : X ↪o Y) (D : Tower n X) {y : Y} (h : ∀ x, e x ≠ y) : (D.map e).block y = bare n :=
  dif_neg fun ⟨x,k⟩ => h x k

theorem Tower.map_id (D : Tower n X) : D.map (RelEmbedding.refl (· ≤ ·)) = D :=
  Tower.ext rfl (funext fun x => D.map_block (RelEmbedding.refl (· ≤ ·)) x)

theorem Tower.map_comp (d : Y ↪o Z) (e : X ↪o Y) (D : Tower n X) : D.map (e.trans d) = (D.map e).map d := by
  refine Tower.ext rfl (funext fun z => ?_)
  by_cases h : ∃ y, d y = z
  · obtain ⟨y,rfl⟩ := h
    rw [Tower.map_block]
    by_cases k : ∃ x, e x = y
    · obtain ⟨x,rfl⟩ := k
      rw [Tower.map_block]
      exact D.map_block (e.trans d) x
    · push Not at k
      rw [Tower.map_off e D k]
      exact Tower.map_off _ D fun x q => k x (d.injective q)
  · push Not at h
    rw [Tower.map_off d _ h]
    exact Tower.map_off _ D fun x q => h (e x) q

end

/-- The points of the pattern of a diagram. -/
inductive Spot (n : ℕ) (X : Type u) where
  | low (q : ℚ)
  | mark (x : X)
  | inner (x : X) (q : ℚ)
  | tail (i : Fin (n+2))

namespace Spot
variable {n : ℕ} {X : Type u} [LinearOrder X]

/-- low points, then for each x the mark x and its piece, then the chain. -/
def enc : Spot n X → ℚ ⊕ₗ ((X ×ₗ WithBot ℚ) ⊕ₗ Fin (n+2))
  | .low q => toLex (.inl q)
  | .mark x => toLex (.inr (toLex (.inl (toLex (x,⊥)))))
  | .inner x q => toLex (.inr (toLex (.inl (toLex (x,(q : WithBot ℚ))))))
  | .tail i => toLex (.inr (toLex (.inr i)))

omit [LinearOrder X] in
theorem enc_injective : Function.Injective (enc (n := n) (X := X)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [enc]

noncomputable instance : LinearOrder (Spot n X) := LinearOrder.lift' enc enc_injective

theorem lt_def (a b : Spot n X) : a < b ↔ enc a < enc b := Iff.rfl

variable {p q : ℚ} {x y : X} {i j : Fin (n+2)}
@[simp] theorem low_low : (low p : Spot n X) < low q ↔ p < q := by simp [lt_def,enc]
@[simp] theorem low_mark : (low p : Spot n X) < mark y ↔ True := by simp [lt_def,enc]
@[simp] theorem low_inner : (low p : Spot n X) < inner y q ↔ True := by simp [lt_def,enc]
@[simp] theorem low_tail : (low p : Spot n X) < tail j ↔ True := by simp [lt_def,enc]
@[simp] theorem mark_low : (mark x : Spot n X) < low q ↔ False := by simp [lt_def,enc]
@[simp] theorem mark_mark : (mark x : Spot n X) < mark y ↔ x < y := by simp [lt_def,enc,Prod.Lex.toLex_lt_toLex]
@[simp] theorem mark_inner : (mark x : Spot n X) < inner y q ↔ x ≤ y := by
  simp [lt_def,enc,Prod.Lex.toLex_lt_toLex,le_iff_lt_or_eq]
@[simp] theorem mark_tail : (mark x : Spot n X) < tail j ↔ True := by simp [lt_def,enc]
@[simp] theorem inner_low : (inner x p : Spot n X) < low q ↔ False := by simp [lt_def,enc]
@[simp] theorem inner_mark : (inner x p : Spot n X) < mark y ↔ x < y := by simp [lt_def,enc,Prod.Lex.toLex_lt_toLex]
@[simp] theorem inner_inner : (inner x p : Spot n X) < inner y q ↔ x < y ∨ x = y ∧ p < q := by
  simp [lt_def,enc,Prod.Lex.toLex_lt_toLex]
@[simp] theorem inner_tail : (inner x p : Spot n X) < tail j ↔ True := by simp [lt_def,enc]
@[simp] theorem tail_low : (tail i : Spot n X) < low q ↔ False := by simp [lt_def,enc]
@[simp] theorem tail_mark : (tail i : Spot n X) < mark y ↔ False := by simp [lt_def,enc]
@[simp] theorem tail_inner : (tail i : Spot n X) < inner y q ↔ False := by simp [lt_def,enc]
@[simp] theorem tail_tail : (tail i : Spot n X) < tail j ↔ i < j := by simp [lt_def,enc]

/-- The move of the points. -/
def map {Y : Type v} (e : X → Y) : Spot n X → Spot n Y
  | .low q => .low q
  | .mark x => .mark (e x)
  | .inner x q => .inner (e x) q
  | .tail i => .tail i

theorem map_lt {Y : Type v} [LinearOrder Y] (e : X ↪o Y) (a b : Spot n X) : map e a < map e b ↔ a < b := by
  cases a <;> cases b <;> simp [map]

end Spot

section
variable {n : ℕ} {X : Type u} [LinearOrder X]

/-- The relation R₁ of the diagram. -/
def Tower.one (D : Tower n X) : Spot n X → Spot n X → Prop
  | .low p, .low q => D.low.P.r₁ p q
  | .mark x, .mark y => x ≤ y
  | .mark x, .inner y _ => x ≤ y
  | .mark _, .tail _ => True
  | .inner x p, .inner y q => x = y ∧ (D.block x).P.r₁ p q
  | .tail i, .tail j => i ≤ j
  | _, _ => False

/-- The relation R₂ of the diagram. -/
def Tower.two (D : Tower n X) : Spot n X → Spot n X → Prop
  | .low p, .low q => D.low.P.r₂ p q
  | .mark x, .mark y => x = y
  | .inner x p, .inner y q => x = y ∧ (D.block x).P.r₂ p q
  | .tail i, .tail j => i ≤ j
  | _, _ => False

open Classical in
/-- The pattern of the diagram on the marks in S. -/
noncomputable def pict (D : Tower n X) (S : Finset X) : Str (Spot n X) where
  U := D.low.P.U.image .low ∪ S.image .mark ∪ S.biUnion (fun x => (D.block x).P.U.image (.inner x)) ∪ Finset.univ.image .tail
  r₁ := D.one
  r₂ := D.two

variable {D : Tower n X} {S : Finset X}

@[simp] theorem in_low {q : ℚ} : (.low q : Spot n X) ∈ (pict D S).U ↔ q ∈ D.low.P.U := by simp [pict]
@[simp] theorem in_mark {x : X} : (.mark x : Spot n X) ∈ (pict D S).U ↔ x ∈ S := by simp [pict]
@[simp] theorem in_inner {x : X} {q : ℚ} : (.inner x q : Spot n X) ∈ (pict D S).U ↔ x ∈ S ∧ q ∈ (D.block x).P.U := by simp [pict]
@[simp] theorem in_tail {i : Fin (n+2)} : (.tail i : Spot n X) ∈ (pict D S).U := by simp [pict]

/-- The ordinals of the diagram, for a numbering g of the marks. -/
noncomputable def val (g : X → ℕ) (D : Tower n X) : Spot n X → Ordinal.{0}
  | .low q => D.low.lab q
  | .mark x => post n (g x)
  | .inner x q => post n (g x) + (1 + (D.block x).lab q)
  | .tail i => ends n i

theorem inner_next {k : ℕ} {ρ : Ordinal.{0}} (h : ρ < block n) : post n k + (1 + ρ) < post n (k+1) := in_block k (one_add_block h)

variable {g : X → ℕ}

theorem block_post (k : ℕ) : block n ≤ post n k := post_zero n ▸ (post_mono n).monotone (Nat.zero_le k)

theorem val_lt (m : StrictMonoOn g S) {a b : Spot n X} (ha : a ∈ (pict D S).U) (hb : b ∈ (pict D S).U) (l : a < b) :
    val g D a < val g D b := by
  have M := post_mono n
  have low {q} (h : q ∈ D.low.P.U) (k : ℕ) : D.low.lab q < post n k := (Piece.lab_block h).trans_le (block_post k)
  cases a <;> cases b <;> simp only [in_low,in_mark,in_inner,Spot.low_low,Spot.mark_low,Spot.mark_mark,Spot.mark_inner,
    Spot.inner_low,Spot.inner_mark,Spot.inner_inner,Spot.tail_low,Spot.tail_mark,Spot.tail_inner,Spot.tail_tail] at ha hb l
  case low.low => exact Piece.lab_lt ha hb l
  case low.mark => exact low ha _
  case low.inner => exact (low ha _).trans_le le_self_add
  case low.tail => exact (low ha 0).trans (post_ends 0 _)
  case mark.mark => exact M (m ha hb l)
  case mark.inner => exact (M.monotone (m.monotoneOn ha hb.1 l)).trans_lt (lt_add_of_pos_right _ (one_add_pos _))
  case mark.tail => exact post_ends _ _
  case inner.mark => exact (inner_next (Piece.lab_block ha.2)).trans_le (M.monotone (m ha.1 hb l))
  case inner.inner =>
    rcases l with l|⟨rfl,l⟩
    · exact ((inner_next (Piece.lab_block ha.2)).trans_le (M.monotone (m ha.1 hb.1 l))).trans_le le_self_add
    · exact (add_lt_add_iff_left _).mpr ((add_lt_add_iff_left _).mpr (Piece.lab_lt ha.2 hb.2 l))
  case inner.tail => exact (inner_next (Piece.lab_block ha.2)).trans (post_ends _ _)
  case tail.tail => exact ends_mono n l

/-- The relations between different points, in their order. -/
theorem val_rel (m : StrictMonoOn g S) {a b : Spot n X} (ha : a ∈ (pict D S).U) (hb : b ∈ (pict D S).U) (l : a < b) :
    (D.one a b ↔ R1 (val g D a) (val g D b)) ∧ (D.two a b ↔ R2 (val g D a) (val g D b)) := by
  have q := val_lt m ha hb l
  have M := post_mono n
  have off {a b : Ordinal.{0}} (h : ¬ R1 a b) : (False ↔ R1 a b) ∧ (False ↔ R2 a b) :=
    ⟨iff_of_false id h,iff_of_false id fun r => h (R2_R1 r)⟩
  have low {q w} (h : q ∈ D.low.P.U) (k : block n ≤ w) : ¬ R1 (D.low.lab q) w := under_free n (Piece.lab_block h) k
  have inn {x q w} (h : q ∈ (D.block x).P.U) (k : post n (g x + 1) ≤ w) :
      ¬ R1 (post n (g x) + (1 + (D.block x).lab q)) w := inside_free n _ (one_add_pos _) (one_add_block (Piece.lab_block h)) k
  have mk {k : ℕ} {w} (l : post n k < w) (h : w ≤ tip n) : R1 (post n k) w ∧ ¬ R2 (post n k) w :=
    ⟨(post_one n k l.le).mpr h,post_wall n k _ le_rfl _ l⟩
  cases a <;> cases b <;> simp only [in_low,in_mark,in_inner,Spot.low_low,Spot.mark_low,Spot.mark_mark,Spot.mark_inner,
    Spot.inner_low,Spot.inner_mark,Spot.inner_inner,Spot.tail_low,Spot.tail_mark,Spot.tail_inner,Spot.tail_tail] at ha hb l <;>
    simp only [val,Tower.one,Tower.two] at q ⊢
  case low.low => exact ⟨Piece.lab_one ha hb,Piece.lab_two ha hb⟩
  case low.mark => exact off (low ha (block_post _))
  case low.inner => exact off (low ha ((block_post _).trans le_self_add))
  case low.tail => exact off (low ha ((block_post 0).trans (post_ends 0 _).le))
  case mark.mark x y => exact ⟨iff_of_true l.le (mk q (post_lt n _).le).1,iff_of_false l.ne (mk q (post_lt n _).le).2⟩
  case mark.inner x y p =>
    have t := mk q ((inner_next (Piece.lab_block hb.2)).trans (post_lt n _)).le
    exact ⟨iff_of_true l t.1,iff_of_false id t.2⟩
  case mark.tail => exact ⟨iff_of_true trivial (mk q (ends_le _)).1,iff_of_false id (mk q (ends_le _)).2⟩
  case inner.mark => exact off (inn ha.2 (M.monotone (m ha.1 hb l)))
  case inner.inner x p y p' =>
    rcases l with l|⟨rfl,l⟩
    · have := inn (w := post n (g y) + (1 + (D.block y).lab p')) ha.2 ((M.monotone (m ha.1 hb.1 l)).trans le_self_add)
      exact ⟨iff_of_false (fun h => l.ne h.1) this,iff_of_false (fun h => l.ne h.1) fun r => this (R2_R1 r)⟩
    · have t := move_iff (post_wall n (g x)) (one_add_pos ((D.block x).lab p)) ((add_le_add_iff_left 1).mpr (Piece.lab_lt ha.2 hb.2 l).le)
      have s := one_add_rel ((D.block x).lab p) ((D.block x).lab p')
      exact ⟨by rw [t.1,s.1,← Piece.lab_one ha.2 hb.2]; exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩,
        by rw [t.2,s.2,← Piece.lab_two ha.2 hb.2]; exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩⟩
  case inner.tail => exact off (inn ha.2 (post_ends _ _).le)
  case tail.tail => exact ⟨iff_of_true l.le (R2_R1 (ends_two l.le)),iff_of_true l.le (ends_two l.le)⟩

theorem one_refl {a : Spot n X} (h : a ∈ (pict D S).U) : D.one a a ∧ D.two a a := by
  cases a <;> try simp only [in_low,in_mark,in_inner] at h
  case low => exact ⟨D.low.pat.refl₁ _ h,D.low.pat.refl₂ _ h⟩
  case mark => exact ⟨le_refl _,rfl⟩
  case inner => exact ⟨⟨rfl,(D.block _).pat.refl₁ _ h.2⟩,rfl,(D.block _).pat.refl₂ _ h.2⟩
  case tail => exact ⟨le_refl _,le_refl _⟩

theorem one_le {a b : Spot n X} (ha : a ∈ (pict D S).U) (hb : b ∈ (pict D S).U) (r : D.one a b) : a ≤ b := by
  rw [← not_lt]
  cases a <;> cases b <;> (try simp only [in_low,in_mark,in_inner] at ha hb) <;> (try simp only [Tower.one] at r) <;>
    try simp only [Spot.low_low,Spot.mark_mark,Spot.inner_mark,Spot.inner_inner,Spot.tail_tail,Spot.tail_mark,not_lt,not_false_eq_true]
  case low.low => exact D.low.pat.le₁ _ ha _ hb r
  case mark.mark => exact r
  case mark.inner => exact r
  case inner.inner =>
    obtain ⟨rfl,r⟩ := r
    simpa using (D.block _).pat.le₁ _ ha.2 _ hb.2 r
  case tail.tail => exact r

theorem two_one {a b : Spot n X} (ha : a ∈ (pict D S).U) (hb : b ∈ (pict D S).U) (r : D.two a b) : D.one a b := by
  cases a <;> cases b <;> (try simp only [in_low,in_mark,in_inner] at ha hb) <;> (try simp only [Tower.one,Tower.two] at r ⊢)
  case low.low => exact D.low.pat.sub₂ _ ha _ hb r
  case mark.mark => exact r.le
  case inner.inner => obtain ⟨rfl,r⟩ := r; exact ⟨rfl,(D.block _).pat.sub₂ _ ha.2 _ hb.2 r⟩
  case tail.tail => exact r

/-- **The pattern of a diagram is the pattern of the ordinals `val`.** -/
theorem pict_iso (m : StrictMonoOn g S) : Str.IsIso (pict D S)
    (Str.ofOrdinals ((pict D S).U.image (val g D))) (val g D) := by
  refine ⟨rfl,fun a ha b hb l => val_lt m ha hb l,fun a ha b hb => ?_⟩
  rcases lt_trichotomy a b with l|rfl|l
  · exact val_rel m ha hb l
  · exact ⟨iff_of_true (one_refl ha).1 (R1_refl _),iff_of_true (one_refl ha).2 (R2_refl _)⟩
  · have q := val_lt m hb ha l
    exact ⟨iff_of_false (fun r => absurd (one_le ha hb r) (not_le.mpr l)) fun r => absurd (R1_le r) (not_le.mpr q),
      iff_of_false (fun r => absurd (one_le ha hb (two_one ha hb r)) (not_le.mpr l)) fun r => absurd (R2_le r) (not_le.mpr q)⟩

theorem val_core {a : Spot n X} (h : a ∈ (pict D S).U) : val g D a < coreBound := by
  have t := tip_core n
  cases a <;> try simp only [in_low,in_mark,in_inner] at h
  case low => exact ((Piece.lab_block h).trans (block_lt_tip n)).trans t
  case mark => exact (post_lt n _).trans t
  case inner => exact ((inner_next (Piece.lab_block h.2)).trans (post_lt n _)).trans t
  case tail => exact (ends_le _).trans_lt t

/-- **For every diagram over every linear order the rule gives a pattern**, and it occurs below C. -/
theorem pict_isPattern (D : Tower n X) (S : Finset X) : (pict D S).IsPattern ∧
    ∃ f : Spot n X → Ordinal.{0}, Str.IsIso (pict D S) (Str.ofOrdinals ((pict D S).U.image f)) f ∧
      ∀ a ∈ (pict D S).U, f a < coreBound := by
  obtain ⟨g,m⟩ := numbering S
  exact ⟨isPattern_of_iso (pict_iso m) (Str.ofOrdinals_isPattern _),val g D,pict_iso m,fun _ h => val_core h⟩

end

section
variable {n : ℕ} {X : Type u} {Y : Type v} [LinearOrder X] [LinearOrder Y]

/-- **The rule keeps both relations**, and what is not related stays so. -/
theorem rel_map (e : X ↪o Y) (D : Tower n X) (a b : Spot n X) :
    ((D.map e).one (a.map e) (b.map e) ↔ D.one a b) ∧ ((D.map e).two (a.map e) (b.map e) ↔ D.two a b) := by
  constructor <;> cases a <;> cases b <;> simp [Spot.map,Tower.one,Tower.two,Tower.map_block] <;> rfl

theorem in_map (e : X ↪o Y) (D : Tower n X) {S : Finset X} {T : Finset Y} (h : ∀ x ∈ S, e x ∈ T) {a : Spot n X}
    (m : a ∈ (pict D S).U) : a.map e ∈ (pict (D.map e) T).U := by
  cases a <;> (try simp only [in_low,in_mark,in_inner] at m) <;> simp only [Spot.map,in_low,in_mark,in_inner,in_tail,Tower.map_block]
  case low => exact m
  case mark => exact h _ m
  case inner => exact ⟨h _ m.1,m.2⟩

/-- The new points are the marks outside the range of the map. -/
theorem new_spots (e : X ↪o Y) (D : Tower n X) {T : Finset Y} {b : Spot n Y}
    (m : b ∈ (pict (D.map e) T).U) : (∃ a : Spot n X, a.map e = b) ∨ ∃ y ∈ T, (∀ x, e x ≠ y) ∧ b = .mark y := by
  cases b with
  | low q => exact Or.inl ⟨.low q,rfl⟩
  | tail i => exact Or.inl ⟨.tail i,rfl⟩
  | mark y =>
    by_cases h : ∃ x, e x = y
    · obtain ⟨x,rfl⟩ := h; exact Or.inl ⟨.mark x,rfl⟩
    · push Not at h; exact Or.inr ⟨y,in_mark.mp m,h,rfl⟩
  | inner y q =>
    by_cases h : ∃ x, e x = y
    · obtain ⟨x,rfl⟩ := h; exact Or.inl ⟨.inner x q,rfl⟩
    · push Not at h
      have := (in_inner.mp m).2
      rw [Tower.map_off e D h] at this
      simp [bare] at this

end

end Twr

end LogicUnity.CrossRepo.MainTrack
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.pict_isPattern
