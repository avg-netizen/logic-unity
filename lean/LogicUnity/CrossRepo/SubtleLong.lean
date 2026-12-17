import LogicUnity.CrossRepo.SubtleErdos
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Rank

/-! Finite charts with long extensions.

`Long A D α xs`: the finite list `xs` is homogeneous for the assignment `A` (inclusion form,
all arities that fit), and this survives `α` rounds of adding one more point of `D` at the end.
It is the statement that `xs` has rank at least `α` in the tree of homogeneous lists.
An infinite homogeneous chart has initial segments that are long for every `α`.

`cap c` is the initial ordinal of the successor of `max ℵ₀ |c|`.
`LongChart D N`: every assignment has a homogeneous list of `N` points of `D` that is long for
every `α` below the `cap` of its last point.  The length `N` is fixed and finite. -/

namespace LogicUnity.CrossRepo.SubtleOmega

open LogicUnity.CrossRepo.SubtleReflection

universe u

variable {Ω : Type u} [LinearOrder Ω]

def HomogFin (A : List Ω → Set (List Ω × ℕ)) (xs : List Ω) : Prop :=
  xs.Pairwise (· < ·) ∧ ∀ s t : List Ω, s.Sublist xs → t.Sublist xs →
    List.Forall₂ (· ≤ ·) s t → ∀ x, s.head? = some x → ∀ p n, (∀ z ∈ p, z < x) →
      (p, n) ∈ A t → (p, n) ∈ A s

theorem HomogFin.sublist {A : List Ω → Set (List Ω × ℕ)} {xs L : List Ω} (H : HomogFin A xs)
    (h : L.Sublist xs) : HomogFin A L :=
  ⟨H.1.sublist h, fun s t hs ht => H.2 s t (hs.trans h) (ht.trans h)⟩

/-- Homogeneous, and extendable for `α` rounds. -/
noncomputable def Long (A : List Ω → Set (List Ω × ℕ)) (D : Set Ω) : Ordinal.{u} → List Ω → Prop :=
  wellFounded_lt.fix fun α prev xs => HomogFin A xs ∧ ∀ β, ∀ h : β < α, ∃ y ∈ D,
    (∀ x ∈ xs, x < y) ∧ prev β h (xs ++ [y])

theorem long_iff {A : List Ω → Set (List Ω × ℕ)} {D : Set Ω} {α : Ordinal.{u}} {xs : List Ω} :
    Long A D α xs ↔ HomogFin A xs ∧ ∀ β < α, ∃ y ∈ D, (∀ x ∈ xs, x < y) ∧ Long A D β (xs ++ [y]) := by
  rw [Long, wellFounded_lt.fix_eq]

section LongLemmas

variable {A : List Ω → Set (List Ω × ℕ)} {D : Set Ω}

theorem Long.homog {α : Ordinal.{u}} {xs : List Ω} (h : Long A D α xs) : HomogFin A xs :=
  (long_iff.mp h).1

theorem Long.mono {α β : Ordinal.{u}} {xs : List Ω} (h : Long A D α xs) (le : β ≤ α) :
    Long A D β xs := by
  obtain ⟨a, b⟩ := long_iff.mp h
  exact long_iff.mpr ⟨a, fun γ hγ => b γ (hγ.trans_le le)⟩

theorem Long.sublist {α : Ordinal.{u}} : ∀ {xs L : List Ω}, Long A D α xs → L.Sublist xs →
    Long A D α L := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  intro xs L h sub
  obtain ⟨a, b⟩ := long_iff.mp h
  refine long_iff.mpr ⟨a.sublist sub, fun β hβ => ?_⟩
  obtain ⟨y, yD, lt, hy⟩ := b β hβ
  exact ⟨y, yD, fun x hx => lt x (sub.subset hx), ih β hβ hy (sub.append (List.Sublist.refl _))⟩

/-- Spend `m` rounds at once. -/
theorem Long.ext {β : Ordinal.{u}} : ∀ {m : ℕ} {xs : List Ω}, Long A D (β + m) xs →
    ∃ ys : List Ω, ys.length = m ∧ Long A D β (xs ++ ys) := by
  intro m
  induction m with
  | zero => intro xs h; exact ⟨[], rfl, by simpa using h⟩
  | succ m ih =>
    intro xs h
    obtain ⟨y, -, -, hy⟩ := (long_iff.mp h).2 (β + m) (by
      push_cast; rw [← add_assoc]; exact Order.lt_succ _)
    obtain ⟨ys, ly, hys⟩ := ih hy
    exact ⟨y :: ys, by simp [ly], by simpa using hys⟩

end LongLemmas

/-- The initial ordinal of the successor of `max ℵ₀ |c|`. -/
noncomputable def cap (c : Ω) : Ordinal.{u} := (Order.succ (Cardinal.mk (ℕ ⊕ Set.Iio c))).ord

theorem cap_inf (c : Ω) : Cardinal.aleph0 ≤ Cardinal.mk (ℕ ⊕ Set.Iio c) := by
  simp

theorem cap_mono {c d : Ω} (h : c ≤ d) : cap c ≤ cap d := by
  apply Cardinal.ord_le_ord.mpr
  apply Order.succ_le_succ
  exact Cardinal.mk_le_of_injective (f := Sum.map id (Set.inclusion (Set.Iio_subset_Iio h)))
    (Function.Injective.sumMap Function.injective_id (Set.inclusion_injective _))

/-- `l·ρ + m` stays below `cap c`. -/
theorem cap_closed (c : Ω) {ρ : Ordinal.{u}} (h : ρ < cap c) (l m : ℕ) :
    (l : Ordinal.{u}) * ρ + m < cap c := by
  have inf : Cardinal.aleph0 ≤ Order.succ (Cardinal.mk (ℕ ⊕ Set.Iio c)) :=
    (cap_inf c).trans (Order.le_succ _)
  have nat : ∀ k : ℕ, (k : Ordinal.{u}) < cap c := fun k =>
    lt_of_lt_of_le (Ordinal.natCast_lt_omega0 k) (by
      rw [← Cardinal.ord_aleph0]; exact Cardinal.ord_le_ord.mpr inf)
  exact Ordinal.isPrincipal_add_ord inf (Ordinal.isPrincipal_mul_ord inf (nat l) h) (nat m)

/-- **A finite homogeneous chart of `N` points with long extensions, for every assignment.** -/
def LongChart (D : Set Ω) (N : ℕ) : Prop :=
  ∀ A : List Ω → Set (List Ω × ℕ), ∃ xs : List Ω, xs.length = N ∧ (∀ x ∈ xs, x ∈ D) ∧
    ∀ c, xs.getLast? = some c → ∀ α < cap c, Long A D α xs

/-! ### The rank of a spoiler win is below `cap` of the top -/

section Positions

variable [WellFoundedLT Ω]

/-- Positions with points at most `c`. -/
def Pos (c : Ω) : Type u := {q : List Ω × ℕ // ∀ x ∈ q.1, x ≤ c}

omit [WellFoundedLT Ω] in
theorem mk_pos_le (c : Ω) : Cardinal.mk (Pos c) ≤ Cardinal.mk (ℕ ⊕ Set.Iio c) := by
  classical
  have e1 : Cardinal.mk (Set.Iic c) ≤ Cardinal.mk (ℕ ⊕ Set.Iio c) := by
    refine Cardinal.mk_le_of_injective
      (f := fun x => if h : x.1 < c then Sum.inr ⟨x.1, h⟩ else Sum.inl 0) ?_
    intro x y e
    have hx := x.2; have hy := y.2
    simp only [Set.mem_Iic] at hx hy
    by_cases h1 : x.1 < c <;> by_cases h2 : y.1 < c <;> simp [h1, h2] at e
    · exact Subtype.ext e
    · exact Subtype.ext ((le_antisymm hx (not_lt.mp h1)).trans (le_antisymm hy (not_lt.mp h2)).symm)
  have e2 : Cardinal.mk (Pos c) ≤ Cardinal.mk (List (Set.Iic c) × ℕ) := by
    refine Cardinal.mk_le_of_injective
      (f := fun q => (q.1.1.attach.map fun x => ⟨x.1, q.2 x.1 x.2⟩, q.1.2)) ?_
    intro x y e
    simp only [Prod.mk.injEq] at e
    apply Subtype.ext
    apply Prod.ext _ e.2
    have := congrArg (List.map Subtype.val) e.1
    simpa [List.map_map, Function.comp_def] using this
  refine e2.trans ?_
  rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
  refine (Cardinal.mul_le_max _ _).trans ?_
  refine max_le (max_le ?_ (cap_inf c)) (cap_inf c)
  exact (Cardinal.mk_list_le_max _).trans (max_le (cap_inf c) e1)

/-- `q'` answers the chosen request of the spoiler win `q`. -/
def After (c : Ω) (q' q : Pos c) : Prop :=
  q.1 ∈ S c ∧ Basic (BelowR Fact c) c q.1.1 q.1.2 ∧
    ∃ ys, Answer (BelowR Fact c) q.1.1 q.1.2 (choice c q.1) ys ∧
      q'.1 = (fList q.1.1 (choice c q.1) ys q.1.2, q.1.2 + (choice c q.1).length)

theorem after_wf (c : Ω) : WellFounded (After c) := by
  refine Subrelation.wf (r := InvImage (· < ·) fun q : Pos c => rank c q.1) ?_
    (InvImage.wf _ wellFounded_lt)
  rintro q' q ⟨h, b, ys, a, e⟩
  show rank c q'.1 < rank c q.1
  rw [e]
  exact ((choice_spec h b).2.2 ys a).2

instance (c : Ω) : IsWellFounded (Pos c) (After c) := ⟨after_wf c⟩

noncomputable def rk {c : Ω} (q : Pos c) : Ordinal.{u} := IsWellFounded.rank (After c) q

theorem rk_lt_cap {c : Ω} (q : Pos c) : rk q < cap c := by
  by_contra! h
  have sub : Set.Iio (cap c) ⊆ Set.range (IsWellFounded.rank (After c)) := fun o ho =>
    IsWellFounded.mem_range_rank_of_le (le_of_lt (lt_of_lt_of_le ho h))
  have h1 := Cardinal.mk_le_mk_of_subset sub
  rw [Cardinal.mk_Iio_ordinal, cap, Cardinal.card_ord] at h1
  have h2 := Cardinal.mk_range_le_lift (f := IsWellFounded.rank (After c))
  rw [Cardinal.lift_id'.{u, u+1}] at h2
  have h3 := h1.trans (h2.trans (Cardinal.lift_le.mpr (mk_pos_le c)))
  exact absurd (Cardinal.lift_le.mp h3) (not_le.mpr (Order.lt_succ _))

end Positions

end LogicUnity.CrossRepo.SubtleOmega

#print axioms LogicUnity.CrossRepo.SubtleOmega.rk_lt_cap
