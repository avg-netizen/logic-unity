import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigDeriv
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# An enumeration of pairs of ordinals by limit ordinals

`Ged a b c d`: the pair (a,b) comes before (c,d) in Gödel's order (first the maximum, then a, then b).
`g l`: the first pair that is not g(p) for a limit p < l. So the limits enumerate the pairs in Gödel's order. This recursion can
be written with the order and the earlier values only; the next module uses this.

`g_le`: both entries of g(l) are at most l. `Closed δ`: every pair of ordinals below δ is g(p) for a limit p < δ.
`closed_card`: every uncountable cardinal is closed.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Cardinal Ordinal Set

set_option autoImplicit false

universe u v

section Goedel
variable {A : Type v} [LinearOrder A]

/-- max(a,b) < max(c,d). -/
def ML (a b c d : A) : Prop := (a < c ∨ a < d) ∧ (b < c ∨ b < d)

/-- Gödel's order of pairs. -/
def Ged (a b c d : A) : Prop := ML a b c d ∨ ¬ ML c d a b ∧ (a < c ∨ a = c ∧ b < d)

theorem ml_iff (a b c d : A) : ML a b c d ↔ max a b < max c d := by
  rw [ML, max_lt_iff, lt_max_iff, lt_max_iff]

/-- The place of a pair in a lexicographic order. -/
def key (p : A × A) : A ×ₗ (A ×ₗ A) := toLex (max p.1 p.2, toLex (p.1, p.2))

theorem key_lt (p q : A × A) : key p < key q ↔ Ged p.1 p.2 q.1 q.2 := by
  simp only [key, Prod.Lex.toLex_lt_toLex, Ged, ml_iff, not_lt]
  constructor
  · rintro (l | ⟨e, l⟩)
    · exact .inl l
    · exact .inr ⟨e.le, l⟩
  · rintro (l | ⟨e, l⟩)
    · exact .inl l
    · rcases e.lt_or_eq with l' | e'
      · exact .inl l'
      · exact .inr ⟨e', l⟩

theorem key_inj {p q : A × A} (h : key p = key q) : p = q := by
  have h1 := congrArg (fun z => (ofLex (ofLex z).2)) h
  exact h1

end Goedel

/-- Limits that are not 0. -/
abbrev Lim (l : Ordinal.{u}) : Prop := Der 1 l

theorem lim_iff (l : Ordinal.{u}) : Lim l ↔ l ≠ 0 ∧ ω ∣ l := by
  rw [Lim, der_iff, W, pow_one]

theorem lim_add {l : Ordinal.{u}} (h : Lim l) {p : Ordinal.{u}} (hp : p < l) (n : ℕ) : p + n < l := by
  have pre := isSuccPrelimit_iff_omega0_dvd.mpr ((lim_iff l).mp h).2
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    have := Order.isSuccPrelimit_iff_succ_lt.mp pre _ ih
    rwa [Order.succ_eq_add_one, add_assoc, ← Nat.cast_succ] at this

theorem not_lim_add (l : Ordinal.{u}) (n : ℕ) : ¬ Lim (l + (n+1 : ℕ)) := by
  intro h
  have := lim_add h (p := l + n) (by rw [add_lt_add_iff_left]; exact_mod_cast Nat.lt_succ_self n) 1
  rw [add_assoc, ← Nat.cast_add] at this
  exact lt_irrefl _ this

theorem lim_unique {l l' : Ordinal.{u}} (h : Lim l) (h' : Lim l') {i j : ℕ} (e : l + i = l' + j) : l = l' ∧ i = j := by
  have key {l l' : Ordinal.{u}} (h' : Lim l') {i j : ℕ} (e : l + i = l' + j) : l' ≤ l := by
    by_contra c
    have := lim_add h' (not_le.mp c) i
    rw [e] at this
    exact absurd this (not_lt.mpr le_self_add)
  obtain rfl := le_antisymm (key h e.symm) (key h' e)
  have := add_left_cancel e
  exact ⟨rfl, by exact_mod_cast this⟩

/-! ### The enumeration -/

theorem fresh_nonempty (l : Ordinal.{u}) (f : Iio l → Ordinal.{u} × Ordinal.{u}) :
    {p | ∀ m : Iio l, Lim m.1 → f m ≠ p}.Nonempty := by
  by_contra e
  have all (p) : ∃ m : Iio l, f m = p := by
    by_contra c
    push Not at c
    exact e ⟨p, fun m _ => c m⟩
  choose i hi using fun o : Ordinal.{u} => all (o, 0)
  refine not_injective_of_ordinal i fun a b h => ?_
  have := (hi a).symm.trans ((congrArg f h).trans (hi b))
  exact congrArg Prod.fst this

theorem key_wf : WellFounded (InvImage (· < ·) (key (A := Ordinal.{u}))) := InvImage.wf _ wellFounded_lt

/-- **The enumeration of pairs.** -/
noncomputable def g (l : Ordinal.{u}) : Ordinal.{u} × Ordinal.{u} :=
  key_wf.min {p | ∀ m : Iio l, Lim m.1 → g m.1 ≠ p} (fresh_nonempty l fun m => g m.1)
termination_by l
decreasing_by all_goals exact m.2

theorem g_mem (l : Ordinal.{u}) : ∀ m < l, Lim m → g m ≠ g l := by
  intro m hm hl
  have := key_wf.min_mem {p | ∀ m : Iio l, Lim m.1 → g m.1 ≠ p} (fresh_nonempty l fun m => g m.1)
  conv_rhs => rw [g]
  exact this ⟨m, hm⟩ hl

theorem g_min {l : Ordinal.{u}} {p : Ordinal.{u} × Ordinal.{u}} (h : key p < key (g l)) :
    ∃ m < l, Lim m ∧ g m = p := by
  by_contra c
  push Not at c
  refine key_wf.not_lt_min {p | ∀ m : Iio l, Lim m.1 → g m.1 ≠ p} (x := p) (fun m hm => c m.1 m.2 hm) ?_
  rw [g] at h
  exact h

theorem g_mono {l l' : Ordinal.{u}} (hl : Lim l) (h : l < l') : key (g l) < key (g l') := by
  rcases lt_trichotomy (key (g l)) (key (g l')) with c | c | c
  · exact c
  · exact absurd (key_inj c) (g_mem l' l h hl)
  · obtain ⟨m, hm, lm, e⟩ := g_min c
    exact absurd e (g_mem l' m (hm.trans h) lm)

theorem g_inj {l l' : Ordinal.{u}} (hl : Lim l) (hl' : Lim l') (e : g l = g l') : l = l' := by
  rcases lt_trichotomy l l' with h | h | h
  · exact absurd e (g_mem l' l h hl)
  · exact h
  · exact absurd e.symm (g_mem l l' h hl')

/-- **The entries of g(l) are at most l.** -/
theorem g_le (l : Ordinal.{u}) : (g l).1 ≤ l ∧ (g l).2 ≤ l := by
  by_contra c
  have big : l < max (g l).1 (g l).2 := by
    rw [lt_max_iff]
    by_contra c'
    push Not at c'
    exact c c'
  have ex (o : Ordinal.{u}) (ho : o ≤ l) : ∃ m < l, Lim m ∧ g m = (o, 0) :=
    g_min ((key_lt _ _).mpr (.inl ((ml_iff _ _ _ _).mpr (lt_of_le_of_lt (max_le ho zero_le) big))))
  choose f hf lf ef using ex
  have mono {o o' : Ordinal.{u}} (ho : o ≤ l) (ho' : o' ≤ l) (h : o < o') : f o ho < f o' ho' := by
    by_contra c
    have k : key ((o, 0) : Ordinal.{u} × Ordinal.{u}) < key (o', 0) := by
      refine (key_lt _ _).mpr (.inl ((ml_iff _ _ _ _).mpr ?_))
      simpa using h
    rcases (not_lt.mp c).lt_or_eq with c | c
    · have := g_mono (lf o' ho') c
      rw [ef, ef] at this
      exact lt_asymm k this
    · have := congrArg g c
      rw [ef, ef] at this
      rw [this] at k
      exact lt_irrefl _ k
  have up : ∀ (o : Ordinal.{u}) (ho : o ≤ l), o ≤ f o ho := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro ho
      by_contra c
      have c := not_le.mp c
      have l1 := (hf o ho).le
      exact absurd (mono l1 ho c) (not_lt.mpr (ih _ c l1))
  exact absurd (hf l le_rfl) (not_lt.mpr (up l le_rfl))

/-- δ is closed: pairs of ordinals below δ are enumerated below δ. -/
def Closed (d : Ordinal.{u}) : Prop := Lim d ∧ ∀ a < d, ∀ b < d, ∃ p < d, Lim p ∧ g p = (a, b)

/-- **Uncountable cardinals are closed.** -/
theorem closed_card {κ : Cardinal.{u}} (h : ℵ₀ < κ) : Closed κ.ord := by
  have o : (ω : Ordinal.{u}) < κ.ord := by rw [← ord_aleph0]; exact ord_lt_ord.mpr h
  have lim : Lim κ.ord := by
    refine (lim_iff _).mpr ⟨(omega0_pos.trans o).ne', ?_⟩
    exact isSuccPrelimit_iff_omega0_dvd.mp (isSuccLimit_ord h.le).isSuccPrelimit
  refine ⟨lim, fun a ha b hb => ?_⟩
  by_contra c
  push Not at c
  -- all pairs enumerated below κ come before (a,b)
  have low {p : Ordinal.{u}} (hp : p < κ.ord) (lp : Lim p) : max (g p).1 (g p).2 ≤ max a b := by
    by_contra l
    have k : key (a, b) < key (g p) := (key_lt _ _).mpr (.inl ((ml_iff _ _ _ _).mpr (not_le.mp l)))
    obtain ⟨m, hm, lm, e⟩ := g_min k
    exact c m (hm.trans hp) lm e
  have lims (i : Iio κ.ord) : ω * Order.succ i.1 < κ.ord ∧ Lim (ω * Order.succ i.1) := by
    refine ⟨isPrincipal_mul_ord h.le o ((isSuccLimit_ord h.le).succ_lt i.2), ?_⟩
    exact (lim_iff _).mpr ⟨(mul_pos omega0_pos (Order.bot_lt_succ _)).ne', dvd_mul_right _ _⟩
  let F (i : Iio κ.ord) : Iic (max a b) × Iic (max a b) :=
    (⟨_, (le_max_left _ _).trans (low (lims i).1 (lims i).2)⟩, ⟨_, (le_max_right _ _).trans (low (lims i).1 (lims i).2)⟩)
  have inj : Function.Injective F := by
    intro i j e
    have e1 := congrArg (fun z => (z.1.1, z.2.1)) e
    have e2 := g_inj (lims i).2 (lims j).2 e1
    have e3 := mul_left_cancel₀ omega0_ne_zero e2
    exact Subtype.ext (Order.succ_injective e3)
  have le := Cardinal.mk_le_of_injective inj
  have mx : max a b < κ.ord := max_lt ha hb
  have small : #(Iic (max a b)) < Cardinal.lift.{u+1} κ := by
    rw [← Order.Iio_succ, Cardinal.mk_Iio_ordinal]
    refine Cardinal.lift_lt.mpr (lt_ord.mp ((isSuccLimit_ord h.le).succ_lt mx))
  rw [Cardinal.mk_Iio_ordinal, card_ord, mk_prod] at le
  simp only [Cardinal.lift_id] at le
  refine absurd le (not_le.mpr (Cardinal.mul_lt_of_lt ?_ small small))
  rw [← Cardinal.lift_aleph0.{u+1, u}]
  exact Cardinal.lift_le.mpr h.le

/-! ### The entries as total functions -/

open Classical in
/-- The first entry of the pair with the number p; 0 if p is not a limit. -/
noncomputable def pi1 (p : Ordinal.{u}) : Ordinal.{u} := if Lim p then (g p).1 else 0

open Classical in
noncomputable def pi2 (p : Ordinal.{u}) : Ordinal.{u} := if Lim p then (g p).2 else 0

theorem pi1_le (p : Ordinal.{u}) : pi1 p ≤ p := by
  unfold pi1; split
  · exact (g_le p).1
  · exact zero_le

theorem pi2_le (p : Ordinal.{u}) : pi2 p ≤ p := by
  unfold pi2; split
  · exact (g_le p).2
  · exact zero_le

theorem Closed.pair {d : Ordinal.{u}} (h : Closed d) {a b : Ordinal.{u}} (ha : a < d) (hb : b < d) :
    ∃ p < d, Lim p ∧ pi1 p = a ∧ pi2 p = b := by
  obtain ⟨p, hp, l, e⟩ := h.2 a ha b hb
  exact ⟨p, hp, l, by rw [pi1, if_pos l, e], by rw [pi2, if_pos l, e]⟩

end LogicUnity.CrossRepo.MainCoitPart
