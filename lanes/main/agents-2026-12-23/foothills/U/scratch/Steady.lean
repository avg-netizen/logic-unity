import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Set.Card

/-!
# Types along the steps `ω ^ a` become constant

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled
patterns, or on the systems E and I.

The algebra behind the decidability of the monadic second-order theory of `(ε₀, <, ≤₁)`. `S` is a finite monoid (types of structures
under sums) with a map `w` (the sum of `ω` copies), where `w (x * y) = x * w (y * x)`. `m a` is the type of the points strictly between `0`
and `ω ^ a`, and `m c * r c` that of the same points followed by `ω ^ c` and its reach.

* `idem_eq`: two elements that fix each other from the left have the same `w`.
* `steady`: `m` is constant from some place on.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsSteady

variable {S : Type*} [Monoid S] {w : S → S}

theorem idem_eq (h : ∀ x y, w (x * y) = x * w (y * x)) {f g : S} (h1 : f * g = g) (h2 : g * f = f) : w f = w g := by
  have k : f * w f = w f := by have := h f 1; rwa [mul_one, one_mul, eq_comm] at this
  have := h f g
  rw [h1, h2, k] at this
  exact this.symm

/-- If the right ideals of `m c`, `m (c + 1)`, `m d`, `m (d + 1)` are the same, the next types are the same. -/
theorem next_eq (h : ∀ x y, w (x * y) = x * w (y * x)) {e e' z r d d' z' r' y y' : S} (h1 : e' = w (e * r)) (h2 : e = e' * z)
    (h3 : d' = w (d * r')) (h4 : d = d' * z') (h5 : d = e * y) (h6 : e = d * y') : e' = d' := by
  have key : ∀ {e e' z r : S}, e' = w (e * r) → e = e' * z → e * r * e = e := fun {e e' z r} h1 h2 => by
    have k : e * r * w (e * r) = w (e * r) := by have := h (e * r) 1; rwa [mul_one, one_mul, eq_comm] at this
    calc e * r * e = e * r * (w (e * r) * z) := by rw [← h1, ← h2]
      _ = w (e * r) * z := by rw [← mul_assoc, k]
      _ = e := by rw [← h1, ← h2]
  have a := key h1 h2
  have b := key h3 h4
  rw [h1, h3]
  refine idem_eq h ?_ ?_
  · rw [← mul_assoc]; congr 1; conv_lhs => rw [h5, ← mul_assoc, a]
    exact h5.symm
  · rw [← mul_assoc]; congr 1; conv_lhs => rw [h6, ← mul_assoc, b]
    exact h6.symm

/-- **The types become constant.** `κ` is a limit, `lim` says that at a limit a type of the form `m c * r c` comes back again and again. -/
theorem steady [Finite S] (h : ∀ x y, w (x * y) = x * w (y * x)) {κ : Ordinal.{0}} (κ0 : 0 < κ) (κs : ∀ c < κ, c + 1 < κ) (m r : Ordinal.{0} → S)
    (succ : ∀ c < κ, m (c + 1) = w (m c * r c)) (lim : ∀ a ≤ κ, ∀ d < a, (∀ c < a, c + 1 < a) → ∃ c, d ≤ c ∧ c < a ∧ m a = w (m c * r c))
    (down : ∀ c a, c ≤ a → a < κ → ∃ y, m a = m c * y) : ∃ c < κ, ∃ p, ∀ a, c < a → a ≤ κ → m a = p := by
  let I : Ordinal.{0} → Set S := fun c => Set.range (m c * ·)
  obtain ⟨c, hc, hm⟩ := (InvImage.wf (fun c => (I c).ncard) (wellFounded_lt (α := ℕ))).has_min {c | c < κ} ⟨0, κ0⟩
  have sub : ∀ a b, a ≤ b → b < κ → I b ⊆ I a := fun a b l l' => by
    obtain ⟨y, hy⟩ := down a b l l'
    rintro _ ⟨z, rfl⟩; exact ⟨y * z, by simp only [hy, mul_assoc]⟩
  have same : ∀ a, c ≤ a → a < κ → I a = I c := fun a l l' =>
    Set.eq_of_subset_of_ncard_le (sub c a l l') (not_lt.1 (hm a l')) (Set.toFinite _)
  have mem : ∀ a b, c ≤ a → a < κ → c ≤ b → b < κ → ∃ z, m a = m b * z := fun a b h1 h2 h3 h4 => by
    have : m a ∈ I b := by rw [same b h3 h4, ← same a h1 h2]; exact ⟨1, mul_one _⟩
    obtain ⟨z, hz⟩ := this; exact ⟨z, hz.symm⟩
  have all : ∀ d, c ≤ d → d < κ → w (m d * r d) = w (m c * r c) := fun d h1 h2 => by
    have l1 : c ≤ d + 1 := h1.trans (le_self_add)
    obtain ⟨z, hz⟩ := mem d (d + 1) h1 h2 l1 (κs d h2)
    obtain ⟨z', hz'⟩ := mem c (c + 1) le_rfl hc le_self_add (κs c hc)
    obtain ⟨y, hy⟩ := mem c d le_rfl hc h1 h2
    obtain ⟨y', hy'⟩ := mem d c h1 h2 le_rfl hc
    have := next_eq h (succ d h2) hz (succ c hc) hz' hy hy'
    rwa [succ d h2, succ c hc] at this
  refine ⟨c, hc, w (m c * r c), fun a l l' => ?_⟩
  by_cases hs : ∀ d < a, d + 1 < a
  · obtain ⟨d, d1, d2, d3⟩ := lim a l' c l hs
    rw [d3]; exact all d d1 (d2.trans_le l')
  · push Not at hs
    obtain ⟨d, d1, d2⟩ := hs
    have e : a = d + 1 := le_antisymm d2 (Order.add_one_le_of_lt d1)
    subst e
    rw [succ d (d1.trans_le l')]; exact all d (Order.lt_add_one_iff.1 l) (d1.trans_le l')

#print axioms steady
end LogicUnity.CrossRepo.RoadFoothillsSteady
