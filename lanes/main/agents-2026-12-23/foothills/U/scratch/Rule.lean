import LogicUnity.CrossRepo.RoadFoothillsMinimal
import Mathlib.SetTheory.Ordinal.Veblen

/-!
# Order 1 over the order alone: the rule for the reach below `ε₀`

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled patterns, or on the systems E and I.

`ρ 0 = 0` and `ρ (ω ^ l + a) = ω ^ l + ρ l + ρ a` for a normal form. `Rel x y`: `x = y`, or `x = θ + ω ^ e` and `x ≤ y ≤ x + ρ e`.

* `rel_shift`: `ξ ↦ y + ξ` keeps `Rel` on the points `ξ > 0`.
* `closing`: a point in the reach of `p` reaches no further than `p`.
* `rule`: **`Rel` is the relation `≤₁` of the order alone below `ε₀`** (known from Carlson; here proved from the definition).
-/

namespace LogicUnity.CrossRepo.RoadFoothillsRule
open Ordinal RoadFoothillBase.Jump RoadFoothillBase.Region RoadFoothillsMinimal

abbrev O := Ordinal.{0}

noncomputable def ρ (a : O) : O :=
  if _h : a ≠ 0 ∧ log ω a < a then ω ^ log ω a + ρ (log ω a) + ρ (a - ω ^ log ω a) else 0
termination_by a
decreasing_by exacts [_h.2, sub_omega0_opow_log_lt _h.1]

theorem ρ_zero : ρ 0 = 0 := by rw [ρ]; simp

theorem lt_pow {a : O} (h : a < ε₀) : a < ω ^ a := by
  by_contra k; exact absurd (epsilon_zero_le_of_omega0_opow_le (not_lt.1 k)) (not_le.2 h)

theorem pow_eps {a : O} (h : a < ε₀) : ω ^ a < ε₀ := by
  have : ω ^ (ε₀ : O) = ε₀ := omega0_opow_epsilon 0
  rw [← this]; exact (opow_lt_opow_iff_right one_lt_omega0).2 h

theorem add_pow {a b c : O} (h : a < ω ^ c) (k : b < ω ^ c) : a + b < ω ^ c := isPrincipal_add_omega0_opow c h k

theorem pow_mono {a b : O} (h : a ≤ b) : (ω : O) ^ a ≤ ω ^ b := opow_le_opow_right omega0_pos h
theorem pow_lt {a b : O} (h : a < b) : (ω : O) ^ a < ω ^ b := (opow_lt_opow_iff_right one_lt_omega0).2 h

theorem dec {a : O} (h : a < ε₀) (h0 : a ≠ 0) : ∃ l a', l < a ∧ a' < a ∧ a = ω ^ l + a' ∧ ρ a = ω ^ l + ρ l + ρ a' ∧ log ω a = l := by
  have l1 : log ω a < a := (lt_opow_iff_log_lt one_lt_omega0 h0).1 (lt_pow h)
  refine ⟨log ω a, a - ω ^ log ω a, l1, sub_omega0_opow_log_lt h0, ?_, ?_, rfl⟩
  · rw [Ordinal.add_sub_cancel_of_le (opow_log_le_self _ h0)]
  · conv_lhs => rw [ρ]
    rw [dif_pos ⟨h0, l1⟩]

theorem dec_add {l a : O} (h : a < ω ^ (l + 1)) (hε : ω ^ l + a < ε₀) : ρ (ω ^ l + a) = ω ^ l + ρ l + ρ a := by
  have h0 : ω ^ l + a ≠ 0 := by have := opow_pos l omega0_pos; exact (this.trans_le le_self_add).ne'
  obtain ⟨l', a', -, -, e, r, k⟩ := dec hε h0
  have : log ω (ω ^ l + a) = l := (log_eq_iff one_lt_omega0 h0 l).2 ⟨le_self_add, add_pow (pow_lt (lt_add_one l)) h⟩
  rw [this] at k; subst k
  rw [r, add_left_cancel e]

theorem ρ_lt {a : O} (h : a < ε₀) (h0 : a ≠ 0) : ρ a < ω ^ (log ω a + 1) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨l, a', l1, l2, e, r, k⟩ := dec h h0
    rw [r, k]
    refine add_pow (add_pow (pow_lt (lt_add_one l)) ?_) ?_
    · rcases eq_or_ne l 0 with rfl | l0
      · rw [ρ_zero]; exact opow_pos _ omega0_pos
      · exact (ih l l1 (l1.trans h) l0).trans_le (pow_mono (add_le_add_left (log_le_self _ _) _))
    · rcases eq_or_ne a' 0 with rfl | l0
      · rw [ρ_zero]; exact opow_pos _ omega0_pos
      · exact (ih a' l2 (l2.trans h) l0).trans_le (pow_mono (by rw [← k]; gcongr))

theorem ρ_lt' {a : O} (h : a < ε₀) : ρ a < ω ^ (a + 1) := by
  rcases eq_or_ne a 0 with rfl | h0
  · rw [ρ_zero]; exact opow_pos _ omega0_pos
  · exact (ρ_lt h h0).trans_le (pow_mono (by gcongr; exact log_le_self _ _))

theorem ρ_mono {a b : O} (h : b < ε₀) (k : a < b) : ρ a < ρ b := by
  induction b using WellFoundedLT.induction generalizing a with
  | ind b ih =>
    obtain ⟨l, b', l1, l2, e, r, hl⟩ := dec h (bot_le.trans_lt k).ne'
    rcases eq_or_ne a 0 with rfl | a0
    · rw [ρ_zero, r]; exact (opow_pos l omega0_pos).trans_le (le_self_add.trans le_self_add)
    obtain ⟨m, a', m1, m2, e', r', hm⟩ := dec (k.trans h) a0
    have lm : m ≤ l := by rw [← hm, ← hl]; exact log_mono_right _ k.le
    rcases lm.eq_or_lt with rfl | lm
    · rw [r, r']
      have : a' < b' := by rw [e, e'] at k; exact lt_of_add_lt_add_left k
      exact (add_lt_add_iff_left _).2 (ih b' l2 (l2.trans h) this)
    · rw [r]
      refine (ρ_lt (k.trans h) a0).trans_le ((pow_mono ?_).trans (le_self_add.trans le_self_add))
      rw [hm]; exact Order.add_one_le_of_lt lm

theorem ρ_mono' {a b : O} (h : b < ε₀) (k : a ≤ b) : ρ a ≤ ρ b := by
  rcases k.eq_or_lt with rfl | k; exacts [le_rfl, (ρ_mono h k).le]

theorem le_ρ {a : O} (h : a < ε₀) : a ≤ ρ a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rcases eq_or_ne a 0 with rfl | a0
    · exact bot_le
    obtain ⟨l, a', -, l2, e, r, -⟩ := dec h a0
    rw [r]; conv_lhs => rw [e]
    exact add_le_add le_self_add (ih a' l2 (l2.trans h))

/-! ### Last exponents -/

theorem below_add {y θ e : O} (h : y < θ + ω ^ e) : y + ω ^ e ≤ θ + ω ^ e := by
  rcases le_total y θ with k | k
  · gcongr
  · obtain ⟨v, rfl⟩ := exists_add_of_le k
    have hv : v < ω ^ e := lt_of_add_lt_add_left h
    rw [add_assoc, add_omega0_opow hv]

theorem last_unique {θ θ' e e' : O} (h : θ + ω ^ e = θ' + ω ^ e') : e = e' := by
  have key : ∀ {θ θ' e e' : O}, θ + ω ^ e = θ' + ω ^ e' → ¬ e < e' := fun {θ θ' e e'} h l => by
    have h1 : θ < θ' + ω ^ e' := by rw [← h]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    have h2 := below_add h1
    rw [← h] at h2
    exact absurd (le_of_add_le_add_left h2) (not_le.2 (pow_lt l))
  exact le_antisymm (not_lt.1 (key h.symm)) (not_lt.1 (key h))

theorem last_exists (x : O) (h : x ≠ 0) : ∃ θ e : O, x = θ + ω ^ e := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    have l1 := sub_omega0_opow_log_lt h
    have e1 := Ordinal.add_sub_cancel_of_le (opow_log_le_self ω h)
    rcases eq_or_ne (x - ω ^ log ω x) 0 with h0 | h0
    · exact ⟨0, log ω x, by rw [h0, add_zero] at e1; rw [zero_add, e1]⟩
    · obtain ⟨θ, e, he⟩ := ih _ l1 h0
      exact ⟨ω ^ log ω x + θ, e, by rw [add_assoc, ← he, e1]⟩

theorem last_lt {x θ e : O} (h : x = θ + ω ^ e) (k : x < ε₀) : e < ε₀ :=
  ((right_le_opow e one_lt_omega0).trans (by rw [h]; exact le_add_self)).trans_lt k

/-! ### The relation -/

def Rel (x y : O) : Prop := x = y ∨ ∃ θ e : O, x = θ + ω ^ e ∧ x ≤ y ∧ y ≤ x + ρ e

theorem Rel.le {x y : O} (h : Rel x y) : x ≤ y := by rcases h with rfl | ⟨_, _, _, h, _⟩; exacts [le_rfl, h]

theorem rel_iff {x y θ e : O} (h : x = θ + ω ^ e) : Rel x y ↔ x ≤ y ∧ y ≤ x + ρ e := by
  constructor
  · rintro (rfl | ⟨θ', e', h', h1, h2⟩)
    · exact ⟨le_rfl, le_self_add⟩
    · rw [last_unique (h.symm.trans h')]; exact ⟨h1, h2⟩
  · exact fun k => .inr ⟨θ, e, h, k⟩

theorem not_rel_zero {y : O} (h : y ≠ 0) : ¬ Rel 0 y := by
  rintro (h' | ⟨θ, e, h', -⟩)
  · exact h h'.symm
  · have : (0 : O) < θ + ω ^ e := (opow_pos e omega0_pos).trans_le le_add_self
    exact this.ne h'

theorem rel_shift {y ξ η : O} (h : ξ ≠ 0) : Rel (y + ξ) (y + η) ↔ Rel ξ η := by
  obtain ⟨θ, e, he⟩ := last_exists ξ h
  rw [rel_iff he, rel_iff (x := y + ξ) (θ := y + θ) (e := e) (by rw [he, add_assoc]), add_le_add_iff_left, add_assoc, add_le_add_iff_left]

/-- The reach is closed. -/
theorem closedA {a η θ e : O} (ha : a < ε₀) (h1 : η = θ + ω ^ e) (h2 : η ≤ ρ a) : η + ρ e ≤ ρ a := by
  induction a using WellFoundedLT.induction generalizing η θ e with
  | ind a ih =>
    have η0 : 0 < η := by rw [h1]; exact (opow_pos e omega0_pos).trans_le le_add_self
    have a0 : a ≠ 0 := by rintro rfl; rw [ρ_zero] at h2; exact absurd h2 (not_le.2 η0)
    obtain ⟨l, a', l1, l2, -, r, -⟩ := dec ha a0
    have shift : ∀ {y ξ : O}, η = y + ξ → ξ ≠ 0 → ∃ θ', ξ = θ' + ω ^ e := fun {y ξ} k hξ => by
      obtain ⟨θ', e', h⟩ := last_exists ξ hξ
      have : e = e' := last_unique (θ := θ) (θ' := y + θ') (by rw [← h1, k, h, add_assoc])
      exact ⟨θ', this ▸ h⟩
    rw [r] at h2 ⊢
    rcases lt_trichotomy η (ω ^ l) with k | k | k
    · have hη : η < ε₀ := k.trans (pow_eps (l1.trans ha))
      have el : e < l := (opow_lt_opow_iff_right one_lt_omega0).1 ((by rw [h1]; exact le_add_self : ω ^ e ≤ η).trans_lt k)
      exact (add_pow k ((ρ_lt' (last_lt h1 hη)).trans_le (pow_mono (Order.add_one_le_of_lt el)))).le.trans (le_self_add.trans le_self_add)
    · have : e = l := last_unique (θ := θ) (θ' := 0) (by rw [← h1, k, zero_add])
      rw [k, this]; exact le_self_add
    · obtain ⟨ξ, hξ⟩ := exists_add_of_le k.le
      have ξ0 : ξ ≠ 0 := by rintro rfl; rw [add_zero] at hξ; exact k.ne' hξ
      rcases le_or_gt ξ (ρ l) with m | m
      · obtain ⟨θ', h'⟩ := shift hξ ξ0
        rw [hξ, add_assoc]
        exact (add_le_add_right (ih l l1 (l1.trans ha) h' m) _).trans le_self_add
      · obtain ⟨ζ, hζ⟩ := exists_add_of_le m.le
        have ζ0 : ζ ≠ 0 := by rintro rfl; rw [add_zero] at hζ; exact m.ne' hζ
        have e2 : η = ω ^ l + ρ l + ζ := by rw [hξ, hζ, add_assoc]
        obtain ⟨θ', h'⟩ := shift e2 ζ0
        rw [e2] at h2 ⊢
        rw [add_assoc]
        exact add_le_add_right (ih a' l2 (l2.trans ha) h' (le_of_add_le_add_left h2)) _

/-- What lies in the reach of `p` reaches no further than `p`. -/
theorem closing {p x θ e θ' e' : O} (_hp : p = θ + ω ^ e) (hx : x = θ' + ω ^ e') (he : e < ε₀) (l : p < x) (h : x ≤ p + ρ e) : x + ρ e' ≤ p + ρ e := by
  obtain ⟨ζ, rfl⟩ := exists_add_of_le l.le
  have ζ0 : ζ ≠ 0 := by rintro rfl; rw [add_zero] at l; exact l.ne rfl
  obtain ⟨θ₂, e₂, h2⟩ := last_exists ζ ζ0
  have : e' = e₂ := last_unique (θ := θ') (θ' := p + θ₂) (by rw [← hx, h2, add_assoc])
  subst this
  rw [add_assoc]
  exact add_le_add_right (closedA he h2 (le_of_add_le_add_left h)) _

theorem closedM {a η θ e : O} (h1 : η = θ + ω ^ e) (h2 : η < ω ^ a) (hη : η < ε₀) : e < a ∧ η + ρ e < ω ^ a := by
  have el : e < a := (opow_lt_opow_iff_right one_lt_omega0).1 ((by rw [h1]; exact le_add_self : ω ^ e ≤ η).trans_lt h2)
  exact ⟨el, add_pow h2 ((ρ_lt' (last_lt h1 hη)).trans_le (pow_mono (Order.add_one_le_of_lt el)))⟩

/-! ### Upwards: copies exist -/

/-- Below the reach of `e` there is either a smaller reach, or the end of a power with a smaller exponent. -/
theorem split {e η : O} (he : e < ε₀) (h : η < ρ e) : (∃ d < e, η ≤ ρ d) ∨ ∃ μ h, h < e ∧ ρ e = μ + ω ^ h + ρ h ∧ μ + ω ^ h ≤ η := by
  induction e using WellFoundedLT.induction generalizing η with
  | ind e ih =>
    have e0 : e ≠ 0 := by rintro rfl; rw [ρ_zero] at h; exact absurd h (not_lt.2 bot_le)
    obtain ⟨l, e', l1, l2, he', r, hl⟩ := dec he e0
    have le1 : ω ^ l ≤ e := by rw [he']; exact le_self_add
    rcases lt_or_ge η (ω ^ l) with k | k
    · exact .inl ⟨η, k.trans_le le1, le_ρ ((k.trans_le le1).trans he)⟩
    rcases eq_or_ne e' 0 with e0' | e0'
    · refine .inr ⟨0, l, l1, ?_, by rwa [zero_add]⟩
      rw [r, e0', ρ_zero, add_zero, zero_add]
    have lt1 : ω ^ l < e := by conv_rhs => rw [he']
                               exact lt_add_of_pos_right _ (pos_iff_ne_zero.2 e0')
    have small : ∀ d ≤ e', d < ω ^ (l + 1) := fun d hd => (hd.trans l2.le).trans_lt (by rw [← hl]; exact lt_opow_succ_log_self one_lt_omega0 e)
    have hr : ∀ d < e', ω ^ l + d < e ∧ ρ (ω ^ l + d) = ω ^ l + ρ l + ρ d := fun d hd => by
      have : ω ^ l + d < e := by conv_rhs => rw [he']
                                 exact (add_lt_add_iff_left _).2 hd
      exact ⟨this, dec_add (small d hd.le) (this.trans he)⟩
    rcases le_or_gt η (ω ^ l + ρ l) with k' | k'
    · obtain ⟨h1, h2⟩ := hr 0 (pos_iff_ne_zero.2 e0')
      exact .inl ⟨_, h1, by rw [h2]; exact k'.trans le_self_add⟩
    · obtain ⟨ζ, rfl⟩ := exists_add_of_le k'.le
      rw [r] at h
      rcases ih e' l2 (l2.trans he) (lt_of_add_lt_add_left h) with ⟨d, d1, d2⟩ | ⟨μ, h', d1, d2, d3⟩
      · obtain ⟨h1, h2⟩ := hr d d1
        exact .inl ⟨_, h1, by rw [h2]; exact add_le_add_right d2 _⟩
      · exact .inr ⟨ω ^ l + ρ l + μ, h', d1.trans l2, by rw [r, d2]; simp only [add_assoc], by
          rw [add_assoc]; exact add_le_add_right d3 _⟩

/-- Every finite tuple below `β` has a copy below `α` that keeps the points below `α`. -/
def Copies (R : O → O → Prop) (α β : O) : Prop := ∀ (A : Type) [Finite A] (z : A → O), (∀ a, z a < β) →
  ∃ w : A → O, ((∀ a b, z a < z b ↔ w a < w b) ∧ ∀ a b, R (z a) (z b) ↔ R (w a) (w b)) ∧ (∀ a, w a < α) ∧ ∀ a, z a < α → w a = z a

theorem Copies.trans {R : O → O → Prop} {α β γ : O} (h : Copies R α β) (k : Copies R β γ) (l : α ≤ β) : Copies R α γ := fun A _ z hz => by
  obtain ⟨w, ⟨w1, w2⟩, w3, w4⟩ := k A z hz
  obtain ⟨u, ⟨u1, u2⟩, u3, u4⟩ := h A w w3
  refine ⟨u, ⟨fun a b => (w1 a b).trans (u1 a b), fun a b => (w2 a b).trans (u2 a b)⟩, u3, fun a ha => ?_⟩
  have := w4 a (ha.trans_le l)
  rw [u4 a (by rwa [this]), this]

/-- One step: the piece from `x` up to `x + ρ d` is shifted below `x`. -/
theorem shift_copy {θ e d x : O} (hx : x = θ + ω ^ e) (hxε : x < ε₀) (hd : d < e) (A : Type) [Finite A] (z : A → O) (hz : ∀ a, z a ≤ x + ρ d) :
    ∃ w : A → O, ((∀ a b, z a < z b ↔ w a < w b) ∧ ∀ a b, Rel (z a) (z b) ↔ Rel (w a) (w b)) ∧ (∀ a, w a < x) ∧ ∀ a, z a < x → w a = z a := by
  classical
  have heε := last_lt hx hxε
  have e0 : e ≠ 0 := (bot_le.trans_lt hd).ne'
  have lim : ∀ y < x, y + 1 < x := fun y hy => by
    have h1 : (1 : O) < ω ^ e := by simpa using pow_lt (pos_iff_ne_zero.2 e0)
    exact ((add_lt_add_iff_left y).2 h1).trans_le (by rw [hx] at hy ⊢; exact below_add hy)
  have hθ : θ < x := by rw [hx]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  -- a bound `u` for the points below `x` and those of their reaches that stay below `x`
  have ex : ∃ u < x, θ ≤ u ∧ ∀ a, z a < x → z a < u ∧ ∀ y, Rel (z a) y → u ≤ y → Rel (z a) x := by
    have one : ∀ p, ∃ u < x, p < x → p < u ∧ ∀ y, Rel p y → u ≤ y → Rel p x := fun p => by
      by_cases hp : p < x
      · rcases eq_or_ne p 0 with rfl | p0
        · exact ⟨0 + 1, lim 0 hp, fun _ => ⟨lt_add_one 0, fun y h1 h2 => absurd h1 (not_rel_zero (by rintro rfl; simp at h2))⟩⟩
        obtain ⟨θ', e', h'⟩ := last_exists p p0
        by_cases h : x ≤ p + ρ e'
        · exact ⟨p + 1, lim p hp, fun _ => ⟨lt_add_one p, fun _ _ _ => (rel_iff h').2 ⟨hp.le, h⟩⟩⟩
        · refine ⟨p + ρ e' + 1, lim _ (not_le.1 h), fun _ => ⟨lt_of_le_of_lt le_self_add (lt_add_one _), fun y h1 h2 => ?_⟩⟩
          exact absurd ((rel_iff h').1 h1).2 (not_le.2 ((lt_add_one _).trans_le h2))
      · exact ⟨θ, hθ, fun k => absurd k hp⟩
    choose u hu1 hu2 using one
    cases nonempty_fintype A
    let s : Finset O := insert θ (Finset.univ.image fun a => u (z a))
    obtain ⟨m, hm, hmax⟩ := s.exists_max_image id ⟨θ, Finset.mem_insert_self _ _⟩
    refine ⟨m, ?_, hmax θ (Finset.mem_insert_self _ _), fun a ha => ?_⟩
    · rcases Finset.mem_insert.1 hm with rfl | hm
      · exact hθ
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hm; exact hu1 _
    · have : u (z a) ≤ m := hmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      obtain ⟨h1, h2⟩ := hu2 _ ha
      exact ⟨h1.trans_le this, fun y k1 k2 => h2 y k1 (this.trans k2)⟩
  obtain ⟨u, ux, θu, hu⟩ := ex
  have hdε := hd.trans heε
  set x' := u + ω ^ d with hx'
  have x'x : x' + ρ d < x := by
    obtain ⟨v, rfl⟩ := exists_add_of_le θu
    have hv : v < ω ^ e := by rw [hx] at ux; exact lt_of_add_lt_add_left ux
    rw [hx', hx, add_assoc, add_assoc]
    exact (add_lt_add_iff_left θ).2 (add_pow hv (add_pow (pow_lt hd) ((ρ_lt' hdε).trans_le (pow_mono (Order.add_one_le_of_lt hd)))))
  have ux' : u < x' := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  have cases' : ∀ a, z a < x ∨ ∃ ζ, ζ ≤ ρ d ∧ z a = x + ζ := fun a => by
    rcases lt_or_ge (z a) x with h | h
    · exact .inl h
    · obtain ⟨ζ, hζ⟩ := exists_add_of_le h
      exact .inr ⟨ζ, by have := hz a; rw [hζ] at this; exact le_of_add_le_add_left this, hζ⟩
  let f : O → O := fun y => if y < x then y else x' + (y - x)
  have f1 : ∀ y < x, f y = y := fun y hy => if_pos hy
  have f2 : ∀ ζ, f (x + ζ) = x' + ζ := fun ζ => by simp [f, not_lt.2 (le_self_add : x ≤ x + ζ)]
  refine ⟨fun a => f (z a), ⟨fun a b => ?_, fun a b => ?_⟩, fun a => ?_, fun a ha => f1 _ ha⟩
  · rcases cases' a with h | ⟨ζ, h1, h⟩ <;> rcases cases' b with k | ⟨ζ', k1, k⟩
    · simp only [f1 _ h, f1 _ k]
    · simp only [f1 _ h, k, f2]
      exact iff_of_true (h.trans_le le_self_add) (((hu a h).1.trans ux').trans_le le_self_add)
    · simp only [f1 _ k, h, f2]
      exact iff_of_false (not_lt.2 (k.le.trans le_self_add)) (not_lt.2 (((hu b k).1.trans ux').le.trans le_self_add))
    · simp only [h, k, f2, add_lt_add_iff_left]
  · rcases cases' a with h | ⟨ζ, h1, h⟩ <;> rcases cases' b with k | ⟨ζ', k1, k⟩
    · simp only [f1 _ h, f1 _ k]
    · simp only [f1 _ h, k, f2]
      have a0 : z a ≠ 0 → ∃ θ' e' : O, z a = θ' + ω ^ e' := last_exists _
      constructor
      · intro r
        have p0 : z a ≠ 0 := fun h0 => not_rel_zero ((bot_le.trans_lt h).trans_le le_self_add).ne' (h0 ▸ r)
        obtain ⟨θ', e', h'⟩ := a0 p0
        refine (rel_iff h').2 ⟨((hu a h).1.trans ux').le.trans le_self_add, ?_⟩
        exact ((add_le_add_right k1 _).trans x'x.le).trans (le_self_add.trans ((rel_iff h').1 r).2)
      · intro r
        have p0 : z a ≠ 0 := fun h0 => not_rel_zero ((bot_le.trans_lt ux').trans_le le_self_add).ne' (h0 ▸ r)
        obtain ⟨θ', e', h'⟩ := a0 p0
        have r2 := (hu a h).2 _ r (ux'.le.trans le_self_add)
        refine (rel_iff h').2 ⟨h.le.trans le_self_add, ?_⟩
        exact (add_le_add_right (k1.trans (ρ_mono heε hd).le) _).trans (closing h' hx (last_lt h' (h.trans hxε)) h ((rel_iff h').1 r2).2)
    · simp only [f1 _ k, h, f2]
      exact iff_of_false (fun r => absurd r.le (not_le.2 (k.trans_le le_self_add))) (fun r => absurd r.le (not_le.2 (((hu b k).1.trans ux').trans_le le_self_add)))
    · simp only [h, k, f2]
      rcases eq_or_ne ζ 0 with rfl | ζ0
      · rw [add_zero, add_zero]
        exact iff_of_true ((rel_iff hx).2 ⟨le_self_add, add_le_add_right (k1.trans (ρ_mono heε hd).le) _⟩) ((rel_iff hx').2 ⟨le_self_add, add_le_add_right k1 _⟩)
      · rw [rel_shift ζ0, rel_shift ζ0]
  · rcases cases' a with h | ⟨ζ, h1, h⟩
    · simp only [f1 _ h]; exact h
    · simp only [h, f2]; exact (add_le_add_right h1 _).trans_lt x'x

theorem copies_self (R : O → O → Prop) (α : O) : Copies R α α := fun _ _ z hz => ⟨z, ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩, hz, fun _ _ => rfl⟩

theorem up {e : O} (he : e < ε₀) : ∀ {θ x y : O}, x = θ + ω ^ e → x < ε₀ → x ≤ y → y ≤ x + ρ e → Copies Rel x y := by
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    intro θ x y hx hxε h1 h2
    induction y using WellFoundedLT.induction with
    | ind y iy =>
      rcases h1.eq_or_lt with rfl | h1
      · exact copies_self _ _
      intro A _ z hz
      by_cases hy : ∃ y' < y, x ≤ y' ∧ ∀ a, z a < y'
      · obtain ⟨y', l1, l2, l3⟩ := hy
        exact iy y' l1 l2 (l1.le.trans h2) A z l3
      · -- some point of the tuple, or `x`, is the last one below `y`
        have : ∃ η, η < ρ e ∧ x + η < y ∧ ∀ a, z a ≤ x + η := by
          cases nonempty_fintype A
          classical
          obtain ⟨m, hm, hmax⟩ := (insert x (Finset.univ.image z)).exists_max_image id ⟨x, Finset.mem_insert_self _ _⟩
          have hx1 : x ≤ m := hmax x (Finset.mem_insert_self _ _)
          have hm1 : m < y := by
            rcases Finset.mem_insert.1 hm with rfl | hm
            · exact h1
            · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hm; exact hz a
          obtain ⟨η, rfl⟩ := exists_add_of_le hx1
          exact ⟨η, lt_of_add_lt_add_left (hm1.trans_le h2), hm1, fun a => hmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))⟩
        obtain ⟨η, η1, η2, η3⟩ := this
        rcases split he η1 with ⟨d, d1, d2⟩ | ⟨μ, h, d1, d2, d3⟩
        · exact shift_copy hx hxε d1 A z fun a => (η3 a).trans (add_le_add_right d2 _)
        · -- through the power `x + μ + ω ^ h`
          have hx2 : x + (μ + ω ^ h) = (x + μ) + ω ^ h := (add_assoc _ _ _).symm
          have l1 : x + (μ + ω ^ h) < y := (add_le_add_right d3 _).trans_lt η2
          have l2 : y ≤ x + (μ + ω ^ h) + ρ h := by rw [add_assoc, ← d2]; exact h2
          have yε : y < ε₀ := by
            refine h2.trans_lt ?_
            have p : ω ^ (ε₀ : O) = ε₀ := omega0_opow_epsilon 0
            have := add_pow (c := ε₀) (a := x) (b := ρ e) (by rwa [p]) ((ρ_lt' he).trans_le (pow_mono (Order.add_one_le_of_lt he)))
            rwa [p] at this
          exact (iy _ l1 le_self_add (l1.le.trans h2)).trans (ih h d1 (d1.trans he) hx2 (l1.trans yε) l1.le l2) le_self_add A z hz

/-! ### Downwards: a finite set that shows the reach -/

theorem witness {e : O} (he : e < ε₀) : ∀ y : O, ∃ G : Finset O, (∀ g ∈ G, y < g ∧ g ≤ y + ρ e) ∧
    ∀ (y' : O) (f : O → O), (∀ g ∈ G, y' < f g ∧ f g < ε₀) → (∀ g ∈ G, ∀ h ∈ G, g < h → f g < f h) → (∀ g ∈ G, ∀ h ∈ G, Rel g h → Rel (f g) (f h)) →
      ∀ t, y' ≤ t → (∀ g ∈ G, f g ≤ t) → y' + ρ e ≤ t := by
  classical
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    intro y
    rcases eq_or_ne e 0 with rfl | e0
    · exact ⟨∅, by simp, fun y' f _ _ _ t ht _ => by rwa [ρ_zero, add_zero]⟩
    obtain ⟨l, e', l1, l2, -, r, -⟩ := dec he e0
    obtain ⟨G, G1, G2⟩ := ih l l1 (l1.trans he) (y + ω ^ l)
    obtain ⟨H, H1, H2⟩ := ih e' l2 (l2.trans he) (y + ω ^ l + ρ l)
    have yl : y < y + ω ^ l := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    refine ⟨insert (y + ω ^ l) (G ∪ H), ?_, ?_⟩
    · intro g hg
      rw [r, ← add_assoc, ← add_assoc]
      rcases Finset.mem_insert.1 hg with rfl | hg
      · exact ⟨yl, le_self_add.trans le_self_add⟩
      rcases Finset.mem_union.1 hg with hg | hg
      · exact ⟨yl.trans (G1 g hg).1, (G1 g hg).2.trans le_self_add⟩
      · exact ⟨(yl.trans_le le_self_add).trans (H1 g hg).1, (H1 g hg).2⟩
    · intro y' f f1 f2 f3 t t1 t2
      have m0 : y + ω ^ l ∈ insert (y + ω ^ l) (G ∪ H) := Finset.mem_insert_self _ _
      have mG : ∀ g ∈ G, g ∈ insert (y + ω ^ l) (G ∪ H) := fun g hg => Finset.mem_insert_of_mem (Finset.mem_union_left _ hg)
      have mH : ∀ g ∈ H, g ∈ insert (y + ω ^ l) (G ∪ H) := fun g hg => Finset.mem_insert_of_mem (Finset.mem_union_right _ hg)
      set x := f (y + ω ^ l) with hx
      obtain ⟨θ, l', hl'⟩ := last_exists x (bot_le.trans_lt (f1 _ m0).1).ne'
      have G3 := G2 x f (fun g hg => ⟨f2 _ m0 _ (mG g hg) (G1 g hg).1, (f1 _ (mG g hg)).2⟩) (fun g hg h hh => f2 g (mG g hg) h (mG h hh)) (fun g hg h hh => f3 g (mG g hg) h (mG h hh))
      have ll : l ≤ l' := by
        by_contra k
        have h1 := G3 (x + ρ l') le_self_add fun g hg => ((rel_iff hl').1 (f3 _ m0 _ (mG g hg) ((rel_iff rfl).2 ⟨(G1 g hg).1.le, (G1 g hg).2⟩))).2
        exact absurd (le_of_add_le_add_left h1) (not_le.2 (ρ_mono (l1.trans he) (not_le.1 k)))
      have hxy : y' + ω ^ l ≤ x := by
        have := (f1 _ m0).1; rw [← hx, hl'] at this
        rw [hl']; exact (add_le_add_right (pow_mono ll) _).trans (below_add this)
      obtain ⟨m, hm, hmax⟩ := (insert (y + ω ^ l) G).exists_max_image f ⟨_, Finset.mem_insert_self _ _⟩
      have hxm : x ≤ f m := hmax _ (Finset.mem_insert_self _ _)
      have G4 := G3 (f m) hxm fun g hg => hmax g (Finset.mem_insert_of_mem hg)
      have hm' : m ∈ insert (y + ω ^ l) (G ∪ H) ∧ m ≤ y + ω ^ l + ρ l := by
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact ⟨m0, le_self_add⟩
        · exact ⟨mG m hm, (G1 m hm).2⟩
      have H3 := H2 (f m) f (fun g hg => ⟨f2 _ hm'.1 _ (mH g hg) (hm'.2.trans_lt (H1 g hg).1), (f1 _ (mH g hg)).2⟩) (fun g hg h hh => f2 g (mH g hg) h (mH h hh)) (fun g hg h hh => f3 g (mH g hg) h (mH h hh))
        t (t2 m hm'.1) fun g hg => t2 g (mH g hg)
      rw [r, ← add_assoc, ← add_assoc]
      exact (add_le_add_left ((add_le_add_left hxy _).trans G4) _).trans H3

theorem down {α β : O} (h : β < ε₀) (l : α ≤ β) (k : Copies Rel α β) : Rel α β := by
  classical
  rcases l.eq_or_lt with rfl | l
  · exact .inl rfl
  have αε := l.trans h
  rcases eq_or_ne α 0 with rfl | α0
  · obtain ⟨w, -, w2, -⟩ := k (Fin 1) (fun _ => 0) fun _ => l
    exact absurd (w2 0) (not_lt.2 bot_le)
  obtain ⟨θ, e, he⟩ := last_exists α α0
  refine (rel_iff he).2 ⟨l.le, ?_⟩
  by_contra hn
  have eε := last_lt he αε
  have hθ : θ < α := by rw [he]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  obtain ⟨G, G1, G2⟩ := witness eε α
  let S : Finset O := insert θ (insert α G)
  let q := S.equivFin
  obtain ⟨w, ⟨w1, w2⟩, w3, w4⟩ := k (Fin S.card) (fun i => (q.symm i).1) fun i => by
    rcases Finset.mem_insert.1 (q.symm i).2 with h' | h'
    · rw [h']; exact hθ.trans l
    rcases Finset.mem_insert.1 h' with h' | h'
    · rw [h']; exact l
    · exact (G1 _ h').2.trans_lt (not_le.1 hn)
  let f : O → O := fun x => if hx : x ∈ S then w (q ⟨x, hx⟩) else 0
  have hf : ∀ x (hx : x ∈ S), f x = w (q ⟨x, hx⟩) := fun x hx => dif_pos hx
  have f1 : ∀ x ∈ S, ∀ y ∈ S, x < y ↔ f x < f y := fun x hx y hy => by
    rw [hf x hx, hf y hy, ← w1]; simp
  have f2 : ∀ x ∈ S, ∀ y ∈ S, Rel x y ↔ Rel (f x) (f y) := fun x hx y hy => by
    rw [hf x hx, hf y hy, ← w2]; simp
  have f3 : ∀ x ∈ S, f x < α := fun x hx => by rw [hf x hx]; exact w3 _
  have mθ : θ ∈ S := Finset.mem_insert_self _ _
  have mα : α ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have mG : ∀ g ∈ G, g ∈ S := fun g hg => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hg)
  have fθ : f θ = θ := by rw [hf θ mθ, w4 _ (by simpa using hθ)]; simp
  have h1 : θ < f α := by rw [← fθ]; exact (f1 _ mθ _ mα).1 hθ
  obtain ⟨θ', e', he'⟩ := last_exists (f α) (bot_le.trans_lt h1).ne'
  have := G2 (f α) f (fun g hg => ⟨(f1 _ mα _ (mG g hg)).1 (G1 g hg).1, (f3 g (mG g hg)).trans αε⟩) (fun g hg h hh => (f1 g (mG g hg) h (mG h hh)).1)
    (fun g hg h hh => (f2 g (mG g hg) h (mG h hh)).1) (f α + ρ e') le_self_add fun g hg =>
      ((rel_iff he').1 ((f2 _ mα _ (mG g hg)).1 ((rel_iff he).2 ⟨(G1 g hg).1.le, (G1 g hg).2⟩))).2
  have ee : e ≤ e' := by
    by_contra k; exact absurd (le_of_add_le_add_left this) (not_le.2 (ρ_mono eε (not_le.1 k)))
  refine absurd (f3 α mα) (not_lt.2 ?_)
  conv_lhs => rw [he]
  refine (add_le_add_right (pow_mono ee) _).trans ?_
  rw [he'] at h1 ⊢; exact below_add h1

/-- **The rule.** Below `ε₀` the relation `≤₁` of the order alone is `Rel`. -/
theorem rule {R : O → O → Prop} (h : ResP (fun _ _ _ => False) R) {α β : O} (hβ : β < ε₀) : R α β ↔ Rel α β := by
  induction β using WellFoundedLT.induction generalizing α with
  | ind β ih =>
    have key : R α β ↔ α ≤ β ∧ Copies Rel α β := by
      rw [h α β]
      refine and_congr_right fun l => forall_congr' fun A => forall_congr' fun _ => forall_congr' fun z => forall_congr' fun hz => exists_congr fun w => ?_
      refine and_congr_left fun h2 => ?_
      have r1 : ∀ a b, R (z a) (z b) ↔ Rel (z a) (z b) := fun a b => ih _ (hz b) ((hz b).trans hβ)
      have r2 : ∀ a b, R (w a) (w b) ↔ Rel (w a) (w b) := fun a b => ih _ ((h2.1 b).trans_le l) (((h2.1 b).trans_le l).trans hβ)
      simp only [Cp, r1, r2, true_and, implies_true]
    rw [key]
    constructor
    · exact fun ⟨l, k⟩ => down hβ l k
    · intro k
      refine ⟨k.le, ?_⟩
      rcases k with rfl | ⟨θ, e, h1, h2, h3⟩
      · exact copies_self _ _
      · exact up (last_lt h1 (h2.trans_lt hβ)) h1 (h2.trans_lt hβ) h2 h3

#print axioms rule
end LogicUnity.CrossRepo.RoadFoothillsRule
