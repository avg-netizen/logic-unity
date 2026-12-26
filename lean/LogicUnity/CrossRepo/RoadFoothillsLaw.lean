import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# A law whose group is ℤ and that leaves many pictures

The law `f (g x) = g (g x)` gives `f = g` in every group. For increasing maps of a well-order it only
says that `f` and `g` agree on the range of `g`. For each sequence `s` of signs there is a well-order
with two increasing maps `f`, `g`, `x < f x`, `x < g x`, that satisfy the law, such that a finite
sequence of signs is shown by a point and its images if and only if it is a part of `s` (`shows_iff`).

Points are pairs `(a, k)`, `k ≤ a`. First the levels `a` are compared, then the numbers `k` in the
order `Less s`, in which each number `k + 1` stands next to `k`, above it if `s k` holds, else below.
General facts about increasing maps; nothing here is about tapes or movers.
-/

namespace LogicUnity.CrossRepo.RoadFoothills.Law

variable (s : ℕ → Prop)

/-- All later numbers are above `k` if `s k`, otherwise below. -/
def Less (k m : ℕ) : Prop := k < m ∧ s k ∨ m < k ∧ ¬ s m

variable {s}

theorem less_irrefl (k : ℕ) : ¬ Less s k k := by unfold Less; omega

theorem less_total {k m : ℕ} (h : k ≠ m) : Less s k m ∨ Less s m k := by
  unfold Less
  rcases lt_or_gt_of_ne h with a | a
  · by_cases b : s k
    · exact Or.inl (Or.inl ⟨a, b⟩)
    · exact Or.inr (Or.inr ⟨a, b⟩)
  · by_cases b : s m
    · exact Or.inr (Or.inl ⟨a, b⟩)
    · exact Or.inl (Or.inr ⟨a, b⟩)

theorem less_trans {k m n : ℕ} (h : Less s k m) (h' : Less s m n) : Less s k n := by
  unfold Less at *
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h' with ⟨c, d⟩ | ⟨c, d⟩
  · exact Or.inl ⟨a.trans c, b⟩
  · rcases lt_trichotomy k n with e | rfl | e
    · exact Or.inl ⟨e, b⟩
    · exact absurd b d
    · exact Or.inr ⟨e, d⟩
  · rcases lt_trichotomy k n with e | rfl | e
    · exact absurd d b
    · exact absurd d b
    · exact absurd d b
  · exact Or.inr ⟨c.trans a, d⟩

theorem less_asymm {k m : ℕ} (h : Less s k m) : ¬ Less s m k := fun h' =>
  less_irrefl k (less_trans h h')

/-- The points. -/
abbrev Pt := {p : ℕ × ℕ // p.2 ≤ p.1}

variable (s) in
/-- The order: levels first, then `Less s`. -/
def Lt (x y : Pt) : Prop := x.1.1 < y.1.1 ∨ x.1.1 = y.1.1 ∧ Less s x.1.2 y.1.2

theorem lt_trans {x y z : Pt} (h : Lt s x y) (h' : Lt s y z) : Lt s x z := by
  unfold Lt at *
  rcases h with a | ⟨a, b⟩ <;> rcases h' with c | ⟨c, d⟩
  · exact Or.inl (a.trans c)
  · exact Or.inl (c ▸ a)
  · exact Or.inl (a ▸ c)
  · exact Or.inr ⟨a.trans c, less_trans b d⟩

theorem lt_irrefl (x : Pt) : ¬ Lt s x x := by
  rintro (a | ⟨_, a⟩)
  · exact a.false
  · exact less_irrefl _ a

theorem lt_total {x y : Pt} (h : x ≠ y) : Lt s x y ∨ Lt s y x := by
  unfold Lt
  rcases lt_trichotomy x.1.1 y.1.1 with a | a | a
  · exact Or.inl (Or.inl a)
  · have : x.1.2 ≠ y.1.2 := fun b => h (Subtype.ext (Prod.ext a b))
    rcases less_total (s := s) this with b | b
    · exact Or.inl (Or.inr ⟨a, b⟩)
    · exact Or.inr (Or.inr ⟨a.symm, b⟩)
  · exact Or.inr (Or.inl a)

/-- Each point has only finitely many points below it. -/
theorem below_finite (x : Pt) : {y : Pt | Lt s y x}.Finite := by
  refine Set.Finite.subset (s := {y : Pt | y.1 ∈ Set.Iic x.1.1 ×ˢ Set.Iic x.1.1}) ?_ ?_
  · exact ((Set.finite_Iic _).prod (Set.finite_Iic _)).preimage Subtype.val_injective.injOn
  · rintro y h
    have : y.1.1 ≤ x.1.1 := by rcases h with a | ⟨a, _⟩ <;> omega
    exact ⟨this, y.2.trans this⟩

/-- The order is a well-order (with `lt_trans`, `lt_irrefl`, `lt_total`). -/
theorem wellFounded : WellFounded (Lt s) := by
  refine Subrelation.wf (r := InvImage (· < ·) fun x => (below_finite (s := s) x).toFinset.card) ?_
    (InvImage.wf _ wellFounded_lt)
  intro x y h
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨x, ?_, ?_⟩)
  · intro z hz
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hz ⊢
    exact lt_trans hz h
  · simpa using h
  · simpa using lt_irrefl x

/-- `f` raises the level, and moves the newest number on to the next one. -/
def f (x : Pt) : Pt :=
  ⟨(x.1.1 + 1, if x.1.2 = x.1.1 then x.1.1 + 1 else x.1.2), by
    have := x.2; split_ifs <;> simp only <;> omega⟩

/-- `g` raises the level. -/
def g (x : Pt) : Pt := ⟨(x.1.1 + 1, x.1.2), by have := x.2; simp only; omega⟩

/-- The law. -/
theorem law (x : Pt) : f (g x) = g (g x) := by
  apply Subtype.ext
  have := x.2
  simp only [f, g]
  rw [if_neg (by omega)]

theorem f_ne_g (a : ℕ) : f ⟨(a, a), le_rfl⟩ ≠ g ⟨(a, a), le_rfl⟩ := fun h => by
  have := congrArg (fun x : Pt => x.1.2) h
  simp [f, g] at this

theorem g_mono {x y : Pt} (h : Lt s x y) : Lt s (g x) (g y) := by
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (by simp only [g]; omega)
  · exact Or.inr ⟨by simp only [g]; omega, h'⟩

theorem f_mono {x y : Pt} (h : Lt s x y) : Lt s (f x) (f y) := by
  obtain ⟨⟨a, k⟩, hk⟩ := x
  obtain ⟨⟨b, m⟩, hm⟩ := y
  simp only at hk hm
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (by simp only [f] at *; omega)
  · simp only at h h'
    subst h
    refine Or.inr ⟨rfl, ?_⟩
    simp only [f]
    unfold Less at *
    split_ifs with c d d
    · subst c; subst d; omega
    · subst c
      rcases h' with ⟨e, _⟩ | ⟨e, n⟩
      · omega
      · exact Or.inr ⟨by omega, n⟩
    · subst d
      rcases h' with ⟨e, n⟩ | ⟨e, _⟩
      · exact Or.inl ⟨by omega, n⟩
      · omega
    · exact h'

theorem lt_f (x : Pt) : Lt s x (f x) := Or.inl (by simp [f])
theorem lt_g (x : Pt) : Lt s x (g x) := Or.inl (by simp [g])

theorem iter_f (a i : ℕ) : f^[i] ⟨(a, a), le_rfl⟩ = ⟨(a + i, a + i), le_rfl⟩ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih]; apply Subtype.ext; simp [f]; omega

/-- A point whose images show the signs `t`. -/
def Shows (s : ℕ → Prop) (n : ℕ) (t : ℕ → Prop) : Prop :=
  ∃ x : Pt, ∀ i < n, (t i → Lt s (g (f^[i] x)) (f (f^[i] x))) ∧
    (¬ t i → Lt s (f (f^[i] x)) (g (f^[i] x)))

/-- A finite sequence of signs is shown exactly if it is a part of `s`. -/
theorem shows_iff {n : ℕ} (hn : 0 < n) {t : ℕ → Prop} :
    Shows s n t ↔ ∃ a, ∀ i < n, (t i ↔ s (a + i)) := by
  have step : ∀ a, (Lt s (g ⟨(a, a), le_rfl⟩) (f ⟨(a, a), le_rfl⟩) ↔ s a) ∧
      (Lt s (f ⟨(a, a), le_rfl⟩) (g ⟨(a, a), le_rfl⟩) ↔ ¬ s a) := fun a => by
    simp only [Lt, f, g, Less, if_true]
    constructor <;> constructor <;> intro h
    · rcases h with h | ⟨_, h | h⟩
      · omega
      · exact h.2
      · omega
    · exact Or.inr ⟨trivial, Or.inl ⟨by omega, h⟩⟩
    · rcases h with h | ⟨_, h | h⟩
      · omega
      · omega
      · exact h.2
    · exact Or.inr ⟨trivial, Or.inr ⟨by omega, h⟩⟩
  constructor
  · rintro ⟨⟨⟨a, k⟩, hk⟩, h⟩
    simp only at hk
    have e : k = a := by
      by_contra ne
      have same : f ⟨(a, k), hk⟩ = g ⟨(a, k), hk⟩ := by
        apply Subtype.ext; simp only [f, g]; rw [if_neg ne]
      have h0 := h 0 hn
      simp only [Function.iterate_zero, id_eq, same] at h0
      by_cases c : t 0
      · exact lt_irrefl _ (h0.1 c)
      · exact lt_irrefl _ (h0.2 c)
    subst e
    refine ⟨k, fun i hi => ?_⟩
    have hi := h i hi
    rw [iter_f, (step (k+i)).1, (step (k+i)).2] at hi
    exact ⟨hi.1, fun c => by_contra fun d => hi.2 d c⟩
  · rintro ⟨a, h⟩
    refine ⟨⟨(a, a), le_rfl⟩, fun i hi => ?_⟩
    rw [iter_f, (step (a+i)).1, (step (a+i)).2, h i hi]
    exact ⟨id, id⟩

end LogicUnity.CrossRepo.RoadFoothills.Law

#print axioms LogicUnity.CrossRepo.RoadFoothills.Law.wellFounded
#print axioms LogicUnity.CrossRepo.RoadFoothills.Law.f_mono
#print axioms LogicUnity.CrossRepo.RoadFoothills.Law.shows_iff
