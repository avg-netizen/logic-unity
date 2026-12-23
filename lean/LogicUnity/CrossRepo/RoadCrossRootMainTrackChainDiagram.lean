import LogicUnity.CrossRepo.RoadCrossRootMainTrackChainMove

/-!
# Diagrams around a chain

* `Small`: a finite pattern in which no two different points are in the relation R₂. `Small.lab_first`: its least copy lies
  below `first`.
* `Diag X`: a diagram over the linear order X: a small pattern `low`, and a small pattern `block x` for each point x of X.
* `Diag.map e`: **the rule**. The block of x becomes the block of e(x); a point outside the range of e gets the empty
  block. No ordinal occurs in it. `Diag.map_id`, `Diag.map_comp`: it is a functor (with equality).
* `full D S`: the finite pattern of the diagram on the marks x ∈ S: the points of `low`, for each x ∈ S the mark x and
  the points of its block, and two last points `base`, `top`. The relations are given by cases (`rule₁`, `rule₂`): a mark is
  ≤₁ all later points; a point of a block is related to points of its block only; base ≤₂ top.
* `full_iso`: it is the pattern of ordinals below C, so **it is a pattern and occurs** (`full_isPattern`), for each X.
* `rule_map`: the rule keeps all relations between old points.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open Alexander313.Carlson Ordinal

universe u v w

namespace Chain

/-! ### Small patterns -/

/-- A finite pattern in which no two different points are in the relation R₂. -/
@[ext] structure Small where
  P : Str ℚ
  pat : P.IsPattern
  disc : ∀ x ∈ P.U, ∀ y ∈ P.U, P.r₂ x y → x = y

namespace Small

variable (A : Small)

/-- The least copy. -/
noncomputable def lab : ℚ → Ordinal.{0} := (exists_minimal_copy_in_core A.P A.pat).choose

theorem lab_iso : Str.IsIso A.P (Str.ofOrdinals (A.P.U.image A.lab)) A.lab :=
  (exists_minimal_copy_in_core A.P A.pat).choose_spec.1

theorem lab_least {g : ℚ → Ordinal.{0}} (h : A.P.CoveringR g) {q : ℚ} (m : q ∈ A.P.U) : A.lab q ≤ g q :=
  (exists_minimal_copy_in_core A.P A.pat).choose_spec.2.2 g h q m

variable {A}

theorem lab_lt {p q : ℚ} (hp : p ∈ A.P.U) (hq : q ∈ A.P.U) (l : p < q) : A.lab p < A.lab q := A.lab_iso.2.1 p hp q hq l

theorem lab_one {p q : ℚ} (hp : p ∈ A.P.U) (hq : q ∈ A.P.U) : A.P.r₁ p q ↔ R1 (A.lab p) (A.lab q) :=
  (A.lab_iso.2.2 p hp q hq).1

/-- Every small pattern is covered by a chain below `first`; so its least copy lies there. -/
theorem lab_first {q : ℚ} (m : q ∈ A.P.U) : A.lab q < first := by
  classical
  obtain ⟨Y,c,b,k⟩ := first_long A.P.U.card
  let e : A.P.U ≃o Y := (A.P.U.orderIsoOfFin rfl).symm.trans (Y.orderIsoOfFin c)
  let g : ℚ → Ordinal.{0} := fun x => if h : x ∈ A.P.U then (e ⟨x,h⟩).val else 0
  have at' {x} (h : x ∈ A.P.U) : g x = (e ⟨x,h⟩).val := dif_pos h
  have cov : A.P.CoveringR g := by
    refine ⟨?_,?_,?_⟩
    · intro x hx y hy l
      rw [at' hx,at' hy]; exact e.strictMono l
    · intro x hx y hy r
      rw [at' hx,at' hy]
      exact k _ (e _).property _ (e _).property (e.monotone (A.pat.le₁ x hx y hy r))
    · intro x hx y hy r
      rw [A.disc x hx y hy r]; exact R2_refl _
  refine (A.lab_least cov m).trans_lt ?_
  rw [at' m]; exact b _ (e _).property

end Small

theorem one_add_shift (a : Ordinal.{0}) : 1 + a = shift 0 (· + 1) a := by
  rcases kinds 0 a with ⟨n,rfl⟩|⟨n,l⟩|⟨n,l⟩
  · rw [shift_at,zero_add,zero_add]
    exact_mod_cast Nat.add_comm 1 n
  · exact (not_lt_zero l).elim
  · rw [shift_off n]
    refine one_add_of_omega0_le ?_
    refine omega0_le.mpr fun n => ?_
    simpa using (l n).le

/-- Adding 1 on the left changes no relation. -/
theorem one_add_one (a b : Ordinal.{0}) : R1 (1+a) (1+b) ↔ R1 a b := by
  rw [one_add_shift,one_add_shift]
  exact (shift_rel free_zero (fun _ _ h => Nat.add_lt_add_right h 1) a b).1

theorem one_add_first {a : Ordinal.{0}} (h : a < first) : 1 + a < first := by
  rcases lt_or_ge a ω with l|l
  · obtain ⟨n,rfl⟩ := lt_omega0.mp l
    have := first_starts.full.limit h
    have e : (1 : Ordinal.{0}) + n = n + 1 := by exact_mod_cast Nat.add_comm 1 n
    rwa [e]
  · rwa [one_add_of_omega0_le l]

theorem one_add_pos (a : Ordinal.{0}) : 0 < 1 + a := zero_lt_one.trans_le le_self_add

/-! ### Diagrams and the rule -/

/-- The empty pattern. -/
def none : Small where
  P := ⟨∅,fun _ _ => False,fun _ _ => False⟩
  pat := by constructor <;> simp
  disc := by simp

/-- A diagram over X. -/
@[ext] structure Diag (X : Type u) where
  low : Small
  block : X → Small

section
variable {X : Type u} {Y : Type v} {Z : Type w} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]

open Classical in
/-- **The rule**: the block of x becomes the block of e(x), all other blocks are empty. -/
noncomputable def Diag.map (e : X ↪o Y) (D : Diag X) : Diag Y :=
  ⟨D.low,fun y => if h : ∃ x, e x = y then D.block h.choose else none⟩

theorem Diag.map_low (e : X ↪o Y) (D : Diag X) : (D.map e).low = D.low := rfl

theorem Diag.map_block (e : X ↪o Y) (D : Diag X) (x : X) : (D.map e).block (e x) = D.block x := by
  have h : ∃ z, e z = e x := ⟨x,rfl⟩
  exact (dif_pos h).trans (congrArg D.block (e.injective h.choose_spec))

theorem Diag.map_off (e : X ↪o Y) (D : Diag X) {y : Y} (h : ∀ x, e x ≠ y) : (D.map e).block y = none :=
  dif_neg fun ⟨x,k⟩ => h x k

theorem Diag.map_id (D : Diag X) : D.map (RelEmbedding.refl (· ≤ ·)) = D :=
  Diag.ext rfl (funext fun x => D.map_block (RelEmbedding.refl (· ≤ ·)) x)

theorem Diag.map_comp (d : Y ↪o Z) (e : X ↪o Y) (D : Diag X) : D.map (e.trans d) = (D.map e).map d := by
  refine Diag.ext rfl (funext fun z => ?_)
  by_cases h : ∃ y, d y = z
  · obtain ⟨y,rfl⟩ := h
    rw [Diag.map_block]
    by_cases k : ∃ x, e x = y
    · obtain ⟨x,rfl⟩ := k
      rw [Diag.map_block]
      exact D.map_block (e.trans d) x
    · push Not at k
      rw [Diag.map_off e D k]
      exact Diag.map_off _ D fun x q => k x (d.injective q)
  · push Not at h
    rw [Diag.map_off d _ h]
    exact Diag.map_off _ D fun x q => h (e x) q

end

/-- The points of the pattern of a diagram. -/
inductive Pt (X : Type u) where
  | low (q : ℚ)
  | mark (x : X)
  | inner (x : X) (q : ℚ)
  | base
  | top

namespace Pt
variable {X : Type u} [LinearOrder X]

/-- low points, then for each x the mark x and its block, then `base` and `top`. -/
def enc : Pt X → ℚ ⊕ₗ ((X ×ₗ WithBot ℚ) ⊕ₗ Bool)
  | .low q => toLex (.inl q)
  | .mark x => toLex (.inr (toLex (.inl (toLex (x,⊥)))))
  | .inner x q => toLex (.inr (toLex (.inl (toLex (x,(q : WithBot ℚ))))))
  | .base => toLex (.inr (toLex (.inr false)))
  | .top => toLex (.inr (toLex (.inr true)))

omit [LinearOrder X] in
theorem enc_injective : Function.Injective (enc (X := X)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [enc]

noncomputable instance : LinearOrder (Pt X) := LinearOrder.lift' enc enc_injective

theorem lt_def (a b : Pt X) : a < b ↔ enc a < enc b := Iff.rfl

variable {p q : ℚ} {x y : X}
@[simp] theorem low_low : (low p : Pt X) < low q ↔ p < q := by simp [lt_def,enc]
@[simp] theorem low_mark : (low p : Pt X) < mark y ↔ True := by simp [lt_def,enc]
@[simp] theorem low_inner : (low p : Pt X) < inner y q ↔ True := by simp [lt_def,enc]
@[simp] theorem low_base : (low p : Pt X) < base ↔ True := by simp [lt_def,enc]
@[simp] theorem low_top : (low p : Pt X) < top ↔ True := by simp [lt_def,enc]
@[simp] theorem mark_low : (mark x : Pt X) < low q ↔ False := by simp [lt_def,enc]
@[simp] theorem mark_mark : (mark x : Pt X) < mark y ↔ x < y := by simp [lt_def,enc,Prod.Lex.toLex_lt_toLex]
@[simp] theorem mark_inner : (mark x : Pt X) < inner y q ↔ x ≤ y := by
  simp [lt_def,enc,Prod.Lex.toLex_lt_toLex,le_iff_lt_or_eq]
@[simp] theorem mark_base : (mark x : Pt X) < base ↔ True := by simp [lt_def,enc]
@[simp] theorem mark_top : (mark x : Pt X) < top ↔ True := by simp [lt_def,enc]
@[simp] theorem inner_low : (inner x p : Pt X) < low q ↔ False := by simp [lt_def,enc]
@[simp] theorem inner_mark : (inner x p : Pt X) < mark y ↔ x < y := by simp [lt_def,enc,Prod.Lex.toLex_lt_toLex]
@[simp] theorem inner_inner : (inner x p : Pt X) < inner y q ↔ x < y ∨ x = y ∧ p < q := by
  simp [lt_def,enc,Prod.Lex.toLex_lt_toLex]
@[simp] theorem inner_base : (inner x p : Pt X) < base ↔ True := by simp [lt_def,enc]
@[simp] theorem inner_top : (inner x p : Pt X) < top ↔ True := by simp [lt_def,enc]
@[simp] theorem base_low : (base : Pt X) < low q ↔ False := by simp [lt_def,enc]
@[simp] theorem base_mark : (base : Pt X) < mark y ↔ False := by simp [lt_def,enc]
@[simp] theorem base_inner : (base : Pt X) < inner y q ↔ False := by simp [lt_def,enc]
@[simp] theorem base_top : (base : Pt X) < top ↔ True := by simp [lt_def,enc]
@[simp] theorem top_low : (top : Pt X) < low q ↔ False := by simp [lt_def,enc]
@[simp] theorem top_mark : (top : Pt X) < mark y ↔ False := by simp [lt_def,enc]
@[simp] theorem top_inner : (top : Pt X) < inner y q ↔ False := by simp [lt_def,enc]
@[simp] theorem top_base : (top : Pt X) < base ↔ False := by simp [lt_def,enc]

/-- The move of the points. -/
def map {Y : Type v} (e : X → Y) : Pt X → Pt Y
  | .low q => .low q
  | .mark x => .mark (e x)
  | .inner x q => .inner (e x) q
  | .base => .base
  | .top => .top

theorem map_lt {Y : Type v} [LinearOrder Y] (e : X ↪o Y) (a b : Pt X) : map e a < map e b ↔ a < b := by
  cases a <;> cases b <;> simp [map]

end Pt

section
variable {X : Type u} [LinearOrder X]

/-- The relation R₁ of the diagram. -/
def rule₁ (D : Diag X) : Pt X → Pt X → Prop
  | .low p, .low q => D.low.P.r₁ p q
  | .mark x, .mark y => x ≤ y
  | .mark x, .inner y _ => x ≤ y
  | .mark _, .base => True
  | .mark _, .top => True
  | .inner x p, .inner y q => x = y ∧ (D.block x).P.r₁ p q
  | .base, .base => True
  | .base, .top => True
  | .top, .top => True
  | _, _ => False

/-- The relation R₂ of the diagram. -/
def rule₂ (a b : Pt X) : Prop := a = b ∨ a = .base ∧ b = .top

open Classical in
/-- The pattern of the diagram on the marks in S. -/
noncomputable def full (D : Diag X) (S : Finset X) : Str (Pt X) where
  U := D.low.P.U.image .low ∪ S.image .mark ∪ S.biUnion (fun x => (D.block x).P.U.image (.inner x)) ∪ {.base,.top}
  r₁ := rule₁ D
  r₂ := rule₂

variable {D : Diag X} {S : Finset X}

@[simp] theorem mem_low {q : ℚ} : (.low q : Pt X) ∈ (full D S).U ↔ q ∈ D.low.P.U := by simp [full]
@[simp] theorem mem_mark {x : X} : (.mark x : Pt X) ∈ (full D S).U ↔ x ∈ S := by simp [full]
@[simp] theorem mem_inner {x : X} {q : ℚ} : (.inner x q : Pt X) ∈ (full D S).U ↔ x ∈ S ∧ q ∈ (D.block x).P.U := by
  simp [full]
@[simp] theorem mem_base : (.base : Pt X) ∈ (full D S).U := by simp [full]
@[simp] theorem mem_top : (.top : Pt X) ∈ (full D S).U := by simp [full]

/-- The ordinals of the diagram, for a numbering g of the marks. -/
noncomputable def lab (g : X → ℕ) (D : Diag X) : Pt X → Ordinal.{0}
  | .low q => D.low.lab q
  | .mark x => mark (g x)
  | .inner x q => mark (g x) + (1 + (D.block x).lab q)
  | .base => base
  | .top => top

theorem mark_top_lt (n : ℕ) : mark n < top := (mark_base n).trans base_top

theorem inner_lt {n : ℕ} {ρ : Ordinal.{0}} (h : ρ < first) : mark n + (1 + ρ) < mark (n+1) := block_lt (one_add_first h)

variable {g : X → ℕ}

theorem lab_lt (m : StrictMonoOn g S) {a b : Pt X} (ha : a ∈ (full D S).U) (hb : b ∈ (full D S).U) (l : a < b) :
    lab g D a < lab g D b := by
  have low {q} (h : q ∈ D.low.P.U) (n : ℕ) : D.low.lab q < mark n := (Small.lab_first h).trans_le (first_mark n)
  cases a <;> cases b <;> try simp only [mem_low,mem_mark,mem_inner,Pt.low_low,Pt.mark_low,Pt.mark_mark,Pt.mark_inner,
    Pt.inner_low,Pt.inner_mark,Pt.inner_inner,Pt.base_low,Pt.base_mark,Pt.base_inner,Pt.top_low,Pt.top_mark,
    Pt.top_inner,Pt.top_base,lt_self_iff_false] at ha hb l
  case low.low => exact Small.lab_lt ha hb l
  case low.mark => exact low ha _
  case low.inner => exact (low ha _).trans_le le_self_add
  case low.base => exact (low ha 0).trans (mark_base 0)
  case low.top => exact (low ha 0).trans (mark_top_lt 0)
  case mark.mark => exact mark_mono (m ha hb l)
  case mark.inner =>
    exact (mark_mono.monotone (m.monotoneOn ha hb.1 l)).trans_lt (lt_add_of_pos_right _ (one_add_pos _))
  case mark.base => exact mark_base _
  case mark.top => exact mark_top_lt _
  case inner.mark =>
    exact (inner_lt (Small.lab_first ha.2)).trans_le (mark_mono.monotone (m ha.1 hb l))
  case inner.inner =>
    rcases l with l|⟨rfl,l⟩
    · exact ((inner_lt (Small.lab_first ha.2)).trans_le (mark_mono.monotone (m ha.1 hb.1 l))).trans_le le_self_add
    · exact (add_lt_add_iff_left _).mpr ((add_lt_add_iff_left _).mpr (Small.lab_lt ha.2 hb.2 l))
  case inner.base => exact (inner_lt (Small.lab_first ha.2)).trans (mark_base _)
  case inner.top => exact (inner_lt (Small.lab_first ha.2)).trans (mark_top_lt _)
  case base.top => exact base_top

theorem rule_refl {a : Pt X} (h : a ∈ (full D S).U) : rule₁ D a a := by
  cases a <;> try simp only [mem_low,mem_mark,mem_inner] at h
  case low => exact D.low.pat.refl₁ _ h
  case mark => exact le_refl _
  case inner => exact ⟨rfl,(D.block _).pat.refl₁ _ h.2⟩
  all_goals trivial

theorem rule_le {a b : Pt X} (ha : a ∈ (full D S).U) (hb : b ∈ (full D S).U) (r : rule₁ D a b) : a ≤ b := by
  rw [← not_lt]
  cases a <;> cases b <;> try simp only [mem_low,mem_mark,mem_inner] at ha hb <;> try simp only [rule₁] at r <;>
    try simp only [Pt.low_low,Pt.mark_mark,Pt.inner_mark,Pt.inner_inner,not_lt]
  case low.low => exact D.low.pat.le₁ _ ha _ hb r
  case mark.mark => exact r
  case mark.inner => exact r
  case inner.inner =>
    obtain ⟨rfl,r⟩ := r
    simpa using (D.block _).pat.le₁ _ ha.2 _ hb.2 r
  case top.base => exact r.elim
  all_goals first | exact lt_irrefl _ | exact le_refl _ | exact le_of_lt (by simp) | simp

theorem lab_one_lt (m : StrictMonoOn g S) {a b : Pt X} (ha : a ∈ (full D S).U) (hb : b ∈ (full D S).U) (l : a < b) :
    rule₁ D a b ↔ R1 (lab g D a) (lab g D b) := by
  have q := lab_lt m ha hb l
  have low {q w} (h : q ∈ D.low.P.U) (k : first ≤ w) : ¬ R1 (D.low.lab q) w := low_free (Small.lab_first h) k
  have inn {x q w} (h : q ∈ (D.block x).P.U) (k : mark (g x + 1) ≤ w) :
      ¬ R1 (mark (g x) + (1 + (D.block x).lab q)) w :=
    inner_free _ (one_add_pos _) (one_add_first (Small.lab_first h)) k
  cases a <;> cases b <;> try simp only [mem_low,mem_mark,mem_inner,Pt.low_low,Pt.mark_low,Pt.mark_mark,Pt.mark_inner,
    Pt.inner_low,Pt.inner_mark,Pt.inner_inner,Pt.base_low,Pt.base_mark,Pt.base_inner,Pt.top_low,Pt.top_mark,
    Pt.top_inner,Pt.top_base,lt_self_iff_false] at ha hb l <;> try simp only [lab,rule₁] at q ⊢
  case low.low => exact Small.lab_one ha hb
  case low.mark => exact iff_of_false id (low ha (first_mark _))
  case low.inner => exact iff_of_false id (low ha ((first_mark _).trans le_self_add))
  case low.base => exact iff_of_false id (low ha first_base.le)
  case low.top => exact iff_of_false id (low ha (first_base.trans base_top).le)
  case mark.mark => exact iff_of_true l.le (marks_chain (m ha hb l).le)
  case mark.inner => exact iff_of_true l ((mark_one _ q.le).mpr
      ((inner_lt (Small.lab_first hb.2)).trans (mark_top_lt _)).le)
  case mark.base => exact iff_of_true trivial ((mark_one _ q.le).mpr base_top.le)
  case mark.top => exact iff_of_true trivial ((mark_one _ q.le).mpr le_rfl)
  case inner.mark => exact iff_of_false id (inn ha.2 (mark_mono.monotone (m ha.1 hb l)))
  case inner.inner =>
    rcases l with l|⟨rfl,l⟩
    · exact iff_of_false (fun h => l.ne h.1)
        (inn ha.2 ((mark_mono.monotone (m ha.1 hb.1 l)).trans le_self_add))
    · rw [inner_iff _ (one_add_pos _) ((add_le_add_iff_left _).mpr (Small.lab_lt ha.2 hb.2 l).le)
        (one_add_first (Small.lab_first hb.2)),one_add_one,← Small.lab_one ha.2 hb.2]
      exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩
  case inner.base => exact iff_of_false id (inn ha.2 (mark_base _).le)
  case inner.top => exact iff_of_false id (inn ha.2 (mark_top_lt _).le)
  case base.top => exact iff_of_true trivial (R2_R1 base_two)

theorem lab_two_lt (m : StrictMonoOn g S) {a b : Pt X} (ha : a ∈ (full D S).U) (hb : b ∈ (full D S).U) (l : a < b) :
    rule₂ a b ↔ R2 (lab g D a) (lab g D b) := by
  have q := lab_lt m ha hb l
  constructor
  · rintro (rfl|⟨rfl,rfl⟩)
    · exact R2_refl _
    · exact base_two
  · intro r
    have k := base_le q r
    cases a <;> try simp only [mem_low,mem_mark,mem_inner] at ha <;> try simp only [lab] at k
    case low => exact absurd ((Small.lab_first ha).trans first_base) (not_lt.mpr k)
    case mark => exact absurd (mark_base _) (not_lt.mpr k)
    case inner => exact absurd ((inner_lt (Small.lab_first ha.2)).trans (mark_base _)) (not_lt.mpr k)
    case base => cases b <;> simp at l; exact Or.inr ⟨rfl,rfl⟩
    case top => cases b <;> simp at l

/-- **The pattern of a diagram is the pattern of the ordinals `lab`.** -/
theorem full_iso (m : StrictMonoOn g S) : Str.IsIso (full D S)
    (Str.ofOrdinals ((full D S).U.image (lab g D))) (lab g D) := by
  refine ⟨rfl,fun a ha b hb l => lab_lt m ha hb l,fun a ha b hb => ?_⟩
  rcases lt_trichotomy a b with l|rfl|l
  · exact ⟨lab_one_lt m ha hb l,lab_two_lt m ha hb l⟩
  · exact ⟨iff_of_true (rule_refl ha) (R1_refl _),iff_of_true (Or.inl rfl) (R2_refl _)⟩
  · have q := lab_lt m hb ha l
    refine ⟨iff_of_false (fun r => absurd (rule_le ha hb r) (not_le.mpr l)) fun r => absurd (R1_le r) (not_le.mpr q),
      iff_of_false ?_ fun r => absurd (R2_le r) (not_le.mpr q)⟩
    rintro (rfl|⟨rfl,rfl⟩)
    · exact lt_irrefl _ l
    · simp at l

theorem lab_core {a : Pt X} (h : a ∈ (full D S).U) : lab g D a < coreBound := by
  cases a <;> try simp only [mem_low,mem_mark,mem_inner] at h
  case low => exact (Small.lab_first h).trans ((first_base.trans base_top).trans top_core)
  case mark => exact (mark_top_lt _).trans top_core
  case inner => exact ((inner_lt (Small.lab_first h.2)).trans (mark_top_lt _)).trans top_core
  case base => exact base_top.trans top_core
  case top => exact top_core

theorem isPattern_of_iso {α β : Type*} [LinearOrder α] [LinearOrder β] {P : Str α} {Q : Str β} {f : α → β}
    (e : Str.IsIso P Q f) (h : Q.IsPattern) : P.IsPattern where
  le₁ x hx y hy r := (e.le_iff hx hy).mp (h.le₁ _ (e.mem hx) _ (e.mem hy) ((e.2.2 x hx y hy).1.mp r))
  sub₂ x hx y hy r := (e.2.2 x hx y hy).1.mpr (h.sub₂ _ (e.mem hx) _ (e.mem hy) ((e.2.2 x hx y hy).2.mp r))
  refl₁ x hx := (e.2.2 x hx x hx).1.mpr (h.refl₁ _ (e.mem hx))
  refl₂ x hx := (e.2.2 x hx x hx).2.mpr (h.refl₂ _ (e.mem hx))
  trans₁ x hx y hy z hz r s := (e.2.2 x hx z hz).1.mpr (h.trans₁ _ (e.mem hx) _ (e.mem hy) _ (e.mem hz)
    ((e.2.2 x hx y hy).1.mp r) ((e.2.2 y hy z hz).1.mp s))
  trans₂ x hx y hy z hz r s := (e.2.2 x hx z hz).2.mpr (h.trans₂ _ (e.mem hx) _ (e.mem hy) _ (e.mem hz)
    ((e.2.2 x hx y hy).2.mp r) ((e.2.2 y hy z hz).2.mp s))
  convex₁ x hx y hy z hz l k r := (e.2.2 x hx y hy).1.mpr (h.convex₁ _ (e.mem hx) _ (e.mem hy) _ (e.mem hz)
    ((e.le_iff hx hy).mpr l) ((e.le_iff hy hz).mpr k) ((e.2.2 x hx z hz).1.mp r))
  respect₂ x hx y hy z hz l k r s := (e.2.2 x hx y hy).2.mpr (h.respect₂ _ (e.mem hx) _ (e.mem hy) _ (e.mem hz)
    ((e.le_iff hx hy).mpr l) ((e.le_iff hy hz).mpr k) ((e.2.2 x hx z hz).2.mp r) ((e.2.2 y hy z hz).1.mp s))

/-- A numbering of finitely many points in their order. -/
theorem numbering (S : Finset X) : ∃ g : X → ℕ, StrictMonoOn g S := by
  classical
  refine ⟨fun x => (S.filter (· < x)).card,fun x hx y _ l => ?_⟩
  refine Finset.card_lt_card ⟨fun z hz => ?_,fun t => ?_⟩
  · obtain ⟨a,b⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨a,b.trans l⟩
  · exact lt_irrefl x (Finset.mem_filter.mp (t (Finset.mem_filter.mpr ⟨hx,l⟩))).2

/-- **For every diagram over every linear order the rule gives a pattern**, and it occurs below C. -/
theorem full_isPattern (D : Diag X) (S : Finset X) : (full D S).IsPattern ∧
    ∃ f : Pt X → Ordinal.{0}, Str.IsIso (full D S) (Str.ofOrdinals ((full D S).U.image f)) f ∧
      ∀ a ∈ (full D S).U, f a < coreBound := by
  obtain ⟨g,m⟩ := numbering S
  exact ⟨isPattern_of_iso (full_iso m) (Str.ofOrdinals_isPattern _),lab g D,full_iso m,fun _ h => lab_core h⟩

end

section
variable {X : Type u} {Y : Type v} [LinearOrder X] [LinearOrder Y]

/-- **The rule keeps the relations**: the old points have the same relations in the new pattern. -/
theorem rule_map (e : X ↪o Y) (D : Diag X) (a b : Pt X) :
    (rule₁ (D.map e) (a.map e) (b.map e) ↔ rule₁ D a b) ∧ (rule₂ (a.map e) (b.map e) ↔ rule₂ a b) := by
  constructor
  · cases a <;> cases b <;> simp [Pt.map,rule₁,Diag.map_low,Diag.map_block]
  · cases a <;> cases b <;> simp [Pt.map,rule₂]

theorem mem_map (e : X ↪o Y) (D : Diag X) {S : Finset X} {T : Finset Y} (h : ∀ x ∈ S, e x ∈ T) {a : Pt X}
    (m : a ∈ (full D S).U) : a.map e ∈ (full (D.map e) T).U := by
  cases a <;> try simp only [mem_low,mem_mark,mem_inner] at m <;>
    simp only [Pt.map,mem_low,mem_mark,mem_inner,Diag.map_block]
  case low => exact m
  case mark => exact h _ m
  case inner => exact ⟨h _ m.1,m.2⟩
  case base => exact mem_base
  case top => exact mem_top

/-- The new points are the marks outside the range of the map. -/
theorem new_points (e : X ↪o Y) (D : Diag X) {T : Finset Y} {b : Pt Y}
    (m : b ∈ (full (D.map e) T).U) : (∃ a : Pt X, a.map e = b) ∨ ∃ y ∈ T, (∀ x, e x ≠ y) ∧ b = .mark y := by
  cases b with
  | low q => exact Or.inl ⟨.low q,rfl⟩
  | base => exact Or.inl ⟨.base,rfl⟩
  | top => exact Or.inl ⟨.top,rfl⟩
  | mark y =>
    by_cases h : ∃ x, e x = y
    · obtain ⟨x,rfl⟩ := h; exact Or.inl ⟨.mark x,rfl⟩
    · push Not at h; exact Or.inr ⟨y,mem_mark.mp m,h,rfl⟩
  | inner y q =>
    by_cases h : ∃ x, e x = y
    · obtain ⟨x,rfl⟩ := h; exact Or.inl ⟨.inner x q,rfl⟩
    · push Not at h
      have := (mem_inner.mp m).2
      rw [Diag.map_off e D h] at this
      simp [none] at this

end

end Chain

end LogicUnity.CrossRepo.MainTrack
