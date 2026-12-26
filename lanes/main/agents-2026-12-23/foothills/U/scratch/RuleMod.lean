import LogicUnity.CrossRepo.RoadFoothillsRule
import LogicUnity.CrossRepo.RoadFoothillBase

/-!
# Order 1 over the order with the colours "remainder modulo `ω ^ s`": the rule for the reach below `ε₀`

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled patterns, or on the systems E and I.

The colour of `x` is `x % ω ^ s`, `s < ε₀`. The points with colour `0` are the multiples of `ω ^ s`; behind each of them lies a stretch of
points that reach nothing. `ρ s a` is the distance to the `a`-th closed point behind such a multiple:
`ρ s 0 = 0` and `ρ s (ω ^ l + a) = ω ^ l + r s l + ρ s a` for a normal form, where `r s l = ρ s (l - s)` for `s ≤ l`, and `0` for `l < s`.
A point `θ + ω ^ e` reaches exactly `r s e` further. For `s = 0` this is the order alone (`RoadFoothillsRule`).

* `rel_shift`: `ξ ↦ y + ξ` keeps the relation on the points `ξ > 0`.
* `step`: a finite set shows how far a point reaches.
* `rule`: **`Rel s` is the relation `≤₁` over the order with these colours, below `ε₀`.**
-/

namespace LogicUnity.CrossRepo.RoadFoothillsRuleMod
open Ordinal RoadFoothillBase
open RoadFoothillsRule (O lt_pow pow_eps add_pow pow_mono pow_lt below_add last_unique last_exists last_lt)

variable {s : O}

noncomputable def ρ (s a : O) : O :=
  if _h : a ≠ 0 ∧ log ω a < a then
    ω ^ log ω a + (if s ≤ log ω a then ρ s (log ω a - s) else 0) + ρ s (a - ω ^ log ω a) else 0
termination_by a
decreasing_by exacts [(sub_le_self _ _).trans_lt _h.2, sub_omega0_opow_log_lt _h.1]

/-- How far a point with last exponent `e` reaches. -/
noncomputable def r (s e : O) : O := if s ≤ e then ρ s (e - s) else 0

theorem r_add (s i : O) : r s (s + i) = ρ s i := by rw [r, if_pos le_self_add, Ordinal.add_sub_cancel]
theorem r_small {e : O} (h : e < s) : r s e = 0 := if_neg (not_le.2 h)
/-- Either `e < s`, or `e = s + i`. -/
theorem cases_e (s e : O) : e < s ∨ ∃ i, e = s + i ∧ i ≤ e := by
  rcases lt_or_ge e s with h | h
  · exact .inl h
  · obtain ⟨i, rfl⟩ := exists_add_of_le h; exact .inr ⟨i, rfl, le_add_self⟩

theorem ρ_zero : ρ s 0 = 0 := by rw [ρ]; simp

theorem dec {a : O} (h : a < ε₀) (h0 : a ≠ 0) : ∃ l a', l < a ∧ a' < a ∧ a = ω ^ l + a' ∧ ρ s a = ω ^ l + r s l + ρ s a' ∧ log ω a = l := by
  have l1 : log ω a < a := (lt_opow_iff_log_lt one_lt_omega0 h0).1 (lt_pow h)
  refine ⟨log ω a, a - ω ^ log ω a, l1, sub_omega0_opow_log_lt h0, ?_, ?_, rfl⟩
  · rw [Ordinal.add_sub_cancel_of_le (opow_log_le_self _ h0)]
  · conv_lhs => rw [ρ]
    rw [dif_pos ⟨h0, l1⟩]; rfl

theorem dec_add {l a : O} (h : a < ω ^ (l + 1)) (hε : ω ^ l + a < ε₀) : ρ s (ω ^ l + a) = ω ^ l + r s l + ρ s a := by
  have h0 : ω ^ l + a ≠ 0 := by have := opow_pos l omega0_pos; exact (this.trans_le le_self_add).ne'
  obtain ⟨l', a', -, -, e, q, k⟩ := dec (s := s) hε h0
  have : log ω (ω ^ l + a) = l := (log_eq_iff one_lt_omega0 h0 l).2 ⟨le_self_add, add_pow (pow_lt (lt_add_one l)) h⟩
  rw [this] at k; subst k
  rw [q, add_left_cancel e]

theorem ρ_lt {a : O} (h : a < ε₀) (h0 : a ≠ 0) : ρ s a < ω ^ (log ω a + 1) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨l, a', l1, l2, e, q, k⟩ := dec (s := s) h h0
    rw [q, k]
    refine add_pow (add_pow (pow_lt (lt_add_one l)) ?_) ?_
    · rcases cases_e s l with h' | ⟨i, rfl, hi⟩
      · rw [r_small h']; exact opow_pos _ omega0_pos
      rw [r_add]
      rcases eq_or_ne i 0 with rfl | l0
      · rw [ρ_zero]; exact opow_pos _ omega0_pos
      · exact (ih i (hi.trans_lt l1) ((hi.trans_lt l1).trans h) l0).trans_le (pow_mono (add_le_add_left ((log_le_self _ _).trans hi) _))
    · rcases eq_or_ne a' 0 with rfl | l0
      · rw [ρ_zero]; exact opow_pos _ omega0_pos
      · exact (ih a' l2 (l2.trans h) l0).trans_le (pow_mono (by rw [← k]; gcongr))

theorem ρ_lt' {a : O} (h : a < ε₀) : ρ s a < ω ^ (a + 1) := by
  rcases eq_or_ne a 0 with rfl | h0
  · rw [ρ_zero]; exact opow_pos _ omega0_pos
  · exact (ρ_lt h h0).trans_le (pow_mono (add_le_add_left (log_le_self _ _) _))

theorem r_lt {e : O} (h : e < ε₀) : r s e < ω ^ (e + 1) := by
  rcases cases_e s e with h' | ⟨i, rfl, hi⟩
  · rw [r_small h']; exact opow_pos _ omega0_pos
  · rw [r_add]; exact (ρ_lt' (hi.trans_lt h)).trans_le (pow_mono (add_le_add_left hi _))

theorem ρ_mono {a b : O} (h : b < ε₀) (k : a < b) : ρ s a < ρ s b := by
  induction b using WellFoundedLT.induction generalizing a with
  | ind b ih =>
    obtain ⟨l, b', l1, l2, e, q, hl⟩ := dec (s := s) h (bot_le.trans_lt k).ne'
    rcases eq_or_ne a 0 with rfl | a0
    · rw [ρ_zero, q]; exact (opow_pos l omega0_pos).trans_le (le_self_add.trans le_self_add)
    obtain ⟨m, a', m1, m2, e', q', hm⟩ := dec (s := s) (k.trans h) a0
    have lm : m ≤ l := by rw [← hm, ← hl]; exact log_mono_right _ k.le
    rcases lm.eq_or_lt with rfl | lm
    · rw [q, q']
      have : a' < b' := by rw [e, e'] at k; exact lt_of_add_lt_add_left k
      exact (add_lt_add_iff_left _).2 (ih b' l2 (l2.trans h) this)
    · rw [q]
      refine (ρ_lt (k.trans h) a0).trans_le ((pow_mono ?_).trans (le_self_add.trans le_self_add))
      rw [hm]; exact Order.add_one_le_of_lt lm

theorem ρ_mono' {a b : O} (h : b < ε₀) (k : a ≤ b) : ρ s a ≤ ρ s b := by
  rcases k.eq_or_lt with rfl | k; exacts [le_rfl, (ρ_mono h k).le]

theorem le_ρ {a : O} (h : a < ε₀) : a ≤ ρ s a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rcases eq_or_ne a 0 with rfl | a0
    · exact bot_le
    obtain ⟨l, a', -, l2, e, q, -⟩ := dec (s := s) h a0
    rw [q]; conv_lhs => rw [e]
    exact add_le_add le_self_add (ih a' l2 (l2.trans h))

/-! ### The relation -/

def Rel (s x y : O) : Prop := x = y ∨ ∃ θ e : O, x = θ + ω ^ e ∧ x ≤ y ∧ y ≤ x + r s e

theorem Rel.le {x y : O} (h : Rel s x y) : x ≤ y := by rcases h with rfl | ⟨_, _, _, h, _⟩; exacts [le_rfl, h]

theorem rel_iff {x y θ e : O} (h : x = θ + ω ^ e) : Rel s x y ↔ x ≤ y ∧ y ≤ x + r s e := by
  constructor
  · rintro (rfl | ⟨θ', e', h', h1, h2⟩)
    · exact ⟨le_rfl, le_self_add⟩
    · rw [last_unique (h.symm.trans h')]; exact ⟨h1, h2⟩
  · exact fun k => .inr ⟨θ, e, h, k⟩

theorem not_rel_zero {y : O} (h : y ≠ 0) : ¬ Rel s 0 y := by
  rintro (h' | ⟨θ, e, h', -⟩)
  · exact h h'.symm
  · have : (0 : O) < θ + ω ^ e := (opow_pos e omega0_pos).trans_le le_add_self
    exact this.ne h'

theorem rel_shift {y ξ η : O} (h : ξ ≠ 0) : Rel s (y + ξ) (y + η) ↔ Rel s ξ η := by
  obtain ⟨θ, e, he⟩ := last_exists ξ h
  rw [rel_iff he, rel_iff (x := y + ξ) (θ := y + θ) (e := e) (by rw [he, add_assoc]), add_le_add_iff_left, add_assoc, add_le_add_iff_left]

/-- The reach is closed. -/
theorem closedA {a η θ e : O} (ha : a < ε₀) (h1 : η = θ + ω ^ e) (h2 : η ≤ ρ s a) : η + r s e ≤ ρ s a := by
  induction a using WellFoundedLT.induction generalizing η θ e with
  | ind a ih =>
    have η0 : 0 < η := by rw [h1]; exact (opow_pos e omega0_pos).trans_le le_add_self
    have a0 : a ≠ 0 := by rintro rfl; rw [ρ_zero] at h2; exact absurd h2 (not_le.2 η0)
    obtain ⟨l, a', l1, l2, -, q, -⟩ := dec (s := s) ha a0
    have shift : ∀ {y ξ : O}, η = y + ξ → ξ ≠ 0 → ∃ θ', ξ = θ' + ω ^ e := fun {y ξ} k hξ => by
      obtain ⟨θ', e', h⟩ := last_exists ξ hξ
      have : e = e' := last_unique (θ := θ) (θ' := y + θ') (by rw [← h1, k, h, add_assoc])
      exact ⟨θ', this ▸ h⟩
    rw [q] at h2 ⊢
    rcases lt_trichotomy η (ω ^ l) with k | k | k
    · have hη : η < ε₀ := k.trans (pow_eps (l1.trans ha))
      have el : e < l := (opow_lt_opow_iff_right one_lt_omega0).1 ((by rw [h1]; exact le_add_self : ω ^ e ≤ η).trans_lt k)
      exact (add_pow k ((r_lt (last_lt h1 hη)).trans_le (pow_mono (Order.add_one_le_of_lt el)))).le.trans (le_self_add.trans le_self_add)
    · have : e = l := last_unique (θ := θ) (θ' := 0) (by rw [← h1, k, zero_add])
      rw [k, this]; exact le_self_add
    · obtain ⟨ξ, hξ⟩ := exists_add_of_le k.le
      have ξ0 : ξ ≠ 0 := by rintro rfl; rw [add_zero] at hξ; exact k.ne' hξ
      rcases le_or_gt ξ (r s l) with m | m
      · obtain ⟨θ', h'⟩ := shift hξ ξ0
        have hl : ∃ i < a, r s l = ρ s i := by
          rcases cases_e s l with h | ⟨i, rfl, hi⟩
          · exact ⟨0, pos_iff_ne_zero.2 a0, by rw [r_small h, ρ_zero]⟩
          · exact ⟨i, hi.trans_lt l1, r_add s i⟩
        obtain ⟨i, i1, i2⟩ := hl
        rw [hξ, add_assoc]
        rw [i2] at m ⊢
        exact (add_le_add_right (ih i i1 (i1.trans ha) h' m) _).trans le_self_add
      · obtain ⟨ζ, hζ⟩ := exists_add_of_le m.le
        have ζ0 : ζ ≠ 0 := by rintro rfl; rw [add_zero] at hζ; exact m.ne' hζ
        have e2 : η = ω ^ l + r s l + ζ := by rw [hξ, hζ, add_assoc]
        obtain ⟨θ', h'⟩ := shift e2 ζ0
        rw [e2] at h2 ⊢
        rw [add_assoc]
        exact add_le_add_right (ih a' l2 (l2.trans ha) h' (le_of_add_le_add_left h2)) _

/-- What lies in the reach of `p` reaches no further than `p`. -/
theorem closing {p x θ' e e' : O} (hx : x = θ' + ω ^ e') (he : e < ε₀) (l : p < x) (h : x ≤ p + r s e) : x + r s e' ≤ p + r s e := by
  obtain ⟨ζ, rfl⟩ := exists_add_of_le l.le
  have ζ0 : ζ ≠ 0 := by rintro rfl; rw [add_zero] at l; exact l.ne rfl
  obtain ⟨θ₂, e₂, h2⟩ := last_exists ζ ζ0
  have : e' = e₂ := last_unique (θ := θ') (θ' := p + θ₂) (by rw [← hx, h2, add_assoc])
  subst this
  have h3 := le_of_add_le_add_left h
  rw [add_assoc]
  refine add_le_add_right ?_ _
  rcases cases_e s e with h' | ⟨i, rfl, hi⟩
  · rw [r_small h'] at h3; exact absurd (le_antisymm h3 bot_le) ζ0
  · rw [r_add] at h3 ⊢; exact closedA (hi.trans_lt he) h2 h3

theorem closedM {a η θ e : O} (h1 : η = θ + ω ^ e) (h2 : η < ω ^ a) (hη : η < ε₀) : e < a ∧ η + r s e < ω ^ a := by
  have el : e < a := (opow_lt_opow_iff_right one_lt_omega0).1 ((by rw [h1]; exact le_add_self : ω ^ e ≤ η).trans_lt h2)
  exact ⟨el, add_pow h2 ((r_lt (last_lt h1 hη)).trans_le (pow_mono (Order.add_one_le_of_lt el)))⟩

/-! ### Colours -/

/-- `x` is a multiple of `ω ^ s` and not `0` iff its last exponent is at least `s`. -/
theorem mul_iff {θ e : O} : (θ + ω ^ e) % ω ^ s = 0 ↔ s ≤ e := by
  constructor
  · intro h
    by_contra k
    push Not at k
    have p : (ω : O) ^ s ≠ 0 := (opow_pos s omega0_pos).ne'
    obtain ⟨q, hq⟩ := dvd_iff_mod_eq_zero.2 h
    have q0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact absurd hq ((opow_pos e omega0_pos).trans_le le_add_self).ne'
    obtain ⟨θ', e', rfl⟩ := last_exists q q0
    rw [mul_add, ← opow_add] at hq
    exact absurd (last_unique hq ▸ le_self_add : s ≤ e) (not_le.2 k)
  · intro h
    obtain ⟨i, rfl⟩ := exists_add_of_le h
    obtain ⟨v, v1, v2⟩ : ∃ v < ω ^ s, θ = ω ^ s * (θ / ω ^ s) + v := ⟨θ % ω ^ s, mod_lt _ (opow_pos s omega0_pos).ne', (div_add_mod _ _).symm⟩
    refine dvd_iff_mod_eq_zero.1 ⟨θ / ω ^ s + ω ^ i, ?_⟩
    rw [mul_add, ← opow_add]
    conv_lhs => rw [v2]
    rw [add_assoc, add_omega0_opow (v1.trans_le (pow_mono le_self_add))]

theorem col_shift {x : O} (h : x % ω ^ s = 0) (ζ : O) : (x + ζ) % ω ^ s = ζ % ω ^ s := by
  obtain ⟨q, rfl⟩ := dvd_iff_mod_eq_zero.2 h
  exact mul_add_mod_self _ _ _

/-! ### Upwards: copies exist -/

theorem split {e η : O} (he : e < ε₀) (h : η < ρ s e) : (∃ d < e, η ≤ ρ s d) ∨ ∃ μ h, h < e ∧ ρ s e = μ + ω ^ h + r s h ∧ μ + ω ^ h ≤ η := by
  induction e using WellFoundedLT.induction generalizing η with
  | ind e ih =>
    have e0 : e ≠ 0 := by rintro rfl; rw [ρ_zero] at h; exact absurd h (not_lt.2 bot_le)
    obtain ⟨l, e', l1, l2, he', q, hl⟩ := dec (s := s) he e0
    have le1 : ω ^ l ≤ e := by rw [he']; exact le_self_add
    rcases lt_or_ge η (ω ^ l) with k | k
    · exact .inl ⟨η, k.trans_le le1, le_ρ ((k.trans_le le1).trans he)⟩
    rcases eq_or_ne e' 0 with e0' | e0'
    · refine .inr ⟨0, l, l1, ?_, by rwa [zero_add]⟩
      rw [q, e0', ρ_zero, add_zero, zero_add]
    have lt1 : ω ^ l < e := by conv_rhs => rw [he']
                               exact lt_add_of_pos_right _ (pos_iff_ne_zero.2 e0')
    have small : ∀ d ≤ e', d < ω ^ (l + 1) := fun d hd => (hd.trans l2.le).trans_lt (by rw [← hl]; exact lt_opow_succ_log_self one_lt_omega0 e)
    have hr : ∀ d < e', ω ^ l + d < e ∧ ρ s (ω ^ l + d) = ω ^ l + r s l + ρ s d := fun d hd => by
      have : ω ^ l + d < e := by conv_rhs => rw [he']
                                 exact (add_lt_add_iff_left _).2 hd
      exact ⟨this, dec_add (small d hd.le) (this.trans he)⟩
    rcases le_or_gt η (ω ^ l + r s l) with k' | k'
    · obtain ⟨h1, h2⟩ := hr 0 (pos_iff_ne_zero.2 e0')
      exact .inl ⟨_, h1, by rw [h2]; exact k'.trans le_self_add⟩
    · obtain ⟨ζ, rfl⟩ := exists_add_of_le k'.le
      rw [q] at h
      rcases ih e' l2 (l2.trans he) (lt_of_add_lt_add_left h) with ⟨d, d1, d2⟩ | ⟨μ, h', d1, d2, d3⟩
      · obtain ⟨h1, h2⟩ := hr d d1
        exact .inl ⟨_, h1, by rw [h2]; exact add_le_add_right d2 _⟩
      · exact .inr ⟨ω ^ l + r s l + μ, h', d1.trans l2, by rw [q, d2]; simp only [add_assoc], by
          rw [add_assoc]; exact add_le_add_right d3 _⟩

/-- Every finite tuple below `β` has a copy below `α` that keeps the points below `α`. -/
def Copies (s : O) (R : O → O → Prop) (α β : O) : Prop := ∀ (A : Type) [Finite A] (z : A → O), (∀ a, z a < β) →
  ∃ w : A → O, Sim (· % ω ^ s) R z w ∧ (∀ a, w a < α) ∧ ∀ a, z a < α → w a = z a

theorem Copies.trans {R : O → O → Prop} {α β γ : O} (h : Copies s R α β) (k : Copies s R β γ) (l : α ≤ β) : Copies s R α γ := fun A _ z hz => by
  obtain ⟨w, w1, w3, w4⟩ := k A z hz
  obtain ⟨u, u1, u3, u4⟩ := h A w w3
  refine ⟨u, w1.trans u1, u3, fun a ha => ?_⟩
  have := w4 a (ha.trans_le l)
  rw [u4 a (by rwa [this]), this]

/-- One step: the piece from `x` up to `x + ρ d` is shifted below `x`. -/
theorem shift_copy {θ i d x : O} (hx : x = θ + ω ^ (s + i)) (hxε : x < ε₀) (hd : d < i) (A : Type) [Finite A] (z : A → O) (hz : ∀ a, z a ≤ x + ρ s d) :
    ∃ w : A → O, Sim (· % ω ^ s) (Rel s) z w ∧ (∀ a, w a < x) ∧ ∀ a, z a < x → w a = z a := by
  classical
  set e := s + i with he
  have heε := last_lt hx hxε
  have iε : i < ε₀ := le_add_self.trans_lt heε
  have hde : s + d < e := (add_lt_add_iff_left s).2 hd
  have e0 : e ≠ 0 := (bot_le.trans_lt hde).ne'
  have re : r s e = ρ s i := r_add s i
  have lim : ∀ y < x, y + 1 < x := fun y hy => by
    have h1 : (1 : O) < ω ^ e := by simpa using pow_lt (pos_iff_ne_zero.2 e0)
    exact ((add_lt_add_iff_left y).2 h1).trans_le (by rw [hx] at hy ⊢; exact below_add hy)
  have hθ : θ < x := by rw [hx]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  -- a bound `u` for the points below `x` and those of their reaches that stay below `x`
  have ex : ∃ u < x, θ ≤ u ∧ ∀ a, z a < x → z a < u ∧ ∀ y, Rel s (z a) y → u ≤ y → Rel s (z a) x := by
    have one : ∀ p, ∃ u < x, p < x → p < u ∧ ∀ y, Rel s p y → u ≤ y → Rel s p x := fun p => by
      by_cases hp : p < x
      · rcases eq_or_ne p 0 with rfl | p0
        · exact ⟨0 + 1, lim 0 hp, fun _ => ⟨lt_add_one 0, fun y h1 h2 => absurd h1 (not_rel_zero (by rintro rfl; simp at h2))⟩⟩
        obtain ⟨θ', e', h'⟩ := last_exists p p0
        by_cases h : x ≤ p + r s e'
        · exact ⟨p + 1, lim p hp, fun _ => ⟨lt_add_one p, fun _ _ _ => (rel_iff h').2 ⟨hp.le, h⟩⟩⟩
        · refine ⟨p + r s e' + 1, lim _ (not_le.1 h), fun _ => ⟨lt_of_le_of_lt le_self_add (lt_add_one _), fun y h1 h2 => ?_⟩⟩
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
  have hdε := hd.trans iε
  set x' := u + ω ^ (s + d) with hx'
  have x'x : x' + ρ s d < x := by
    obtain ⟨v, rfl⟩ := exists_add_of_le θu
    have hv : v < ω ^ e := by rw [hx] at ux; exact lt_of_add_lt_add_left ux
    rw [hx', hx, add_assoc, add_assoc]
    exact (add_lt_add_iff_left θ).2 (add_pow hv (add_pow (pow_lt hde) ((ρ_lt' hdε).trans_le (pow_mono ((Order.add_one_le_of_lt hd).trans le_add_self)))))
  have ux' : u < x' := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  have cases' : ∀ a, z a < x ∨ ∃ ζ, ζ ≤ ρ s d ∧ z a = x + ζ := fun a => by
    rcases lt_or_ge (z a) x with h | h
    · exact .inl h
    · obtain ⟨ζ, hζ⟩ := exists_add_of_le h
      exact .inr ⟨ζ, by have := hz a; rw [hζ] at this; exact le_of_add_le_add_left this, hζ⟩
  let f : O → O := fun y => if y < x then y else x' + (y - x)
  have f1 : ∀ y < x, f y = y := fun y hy => if_pos hy
  have f2 : ∀ ζ, f (x + ζ) = x' + ζ := fun ζ => by simp [f, not_lt.2 (le_self_add : x ≤ x + ζ)]
  refine ⟨fun a => f (z a), ⟨fun a b => ?_, fun a => ?_, fun a b => ?_⟩, fun a => ?_, fun a ha => f1 _ ha⟩
  · rcases cases' a with h | ⟨ζ, h1, h⟩ <;> rcases cases' b with k | ⟨ζ', k1, k⟩
    · simp only [f1 _ h, f1 _ k]
    · simp only [f1 _ h, k, f2]
      exact iff_of_true (h.trans_le le_self_add) (((hu a h).1.trans ux').trans_le le_self_add)
    · simp only [f1 _ k, h, f2]
      exact iff_of_false (not_lt.2 (k.le.trans le_self_add)) (not_lt.2 (((hu b k).1.trans ux').le.trans le_self_add))
    · simp only [h, k, f2, add_lt_add_iff_left]
  · rcases cases' a with h | ⟨ζ, h1, h⟩
    · simp only [f1 _ h]
    · simp only [h, f2]
      rw [col_shift (by rw [hx]; exact mul_iff.2 le_self_add), col_shift (by rw [hx']; exact mul_iff.2 le_self_add)]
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
        exact (add_le_add_right (k1.trans ((ρ_mono iε hd).le.trans re.ge)) _).trans (closing hx (last_lt h' (h.trans hxε)) h ((rel_iff h').1 r2).2)
    · simp only [f1 _ k, h, f2]
      exact iff_of_false (fun r => absurd r.le (not_le.2 (k.trans_le le_self_add))) (fun r => absurd r.le (not_le.2 (((hu b k).1.trans ux').trans_le le_self_add)))
    · simp only [h, k, f2]
      rcases eq_or_ne ζ 0 with rfl | ζ0
      · rw [add_zero, add_zero]
        exact iff_of_true ((rel_iff hx).2 ⟨le_self_add, add_le_add_right (k1.trans ((ρ_mono iε hd).le.trans re.ge)) _⟩) ((rel_iff hx').2 ⟨le_self_add, add_le_add_right (k1.trans (r_add s d).ge) _⟩)
      · rw [rel_shift ζ0, rel_shift ζ0]
  · rcases cases' a with h | ⟨ζ, h1, h⟩
    · simp only [f1 _ h]; exact h
    · simp only [h, f2]; exact (add_le_add_right h1 _).trans_lt x'x

theorem copies_self (R : O → O → Prop) (α : O) : Copies s R α α := fun _ _ z hz => ⟨z, .refl z, hz, fun _ _ => rfl⟩

theorem up {e : O} (he : e < ε₀) : ∀ {θ x y : O}, x = θ + ω ^ (s + e) → x < ε₀ → x ≤ y → y ≤ x + ρ s e → Copies s (Rel s) x y := by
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
        have : ∃ η, η < ρ s e ∧ x + η < y ∧ ∀ a, z a ≤ x + η := by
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
        · -- through the point `x + μ + ω ^ h`
          rcases cases_e s h with hs | ⟨j, rfl, hj⟩
          · rw [d2, r_small hs, add_zero] at η1; exact absurd η1 (not_lt.2 d3)
          rw [r_add] at d2
          have hx2 : x + (μ + ω ^ (s + j)) = (x + μ) + ω ^ (s + j) := (add_assoc _ _ _).symm
          have l1 : x + (μ + ω ^ (s + j)) < y := (add_le_add_right d3 _).trans_lt η2
          have l2 : y ≤ x + (μ + ω ^ (s + j)) + ρ s j := by rw [add_assoc, ← d2]; exact h2
          have yε : y < ε₀ := by
            refine h2.trans_lt ?_
            have p : ω ^ (ε₀ : O) = ε₀ := omega0_opow_epsilon 0
            have := add_pow (c := ε₀) (a := x) (b := ρ s e) (by rwa [p]) ((ρ_lt' he).trans_le (pow_mono (Order.add_one_le_of_lt he)))
            rwa [p] at this
          exact (iy _ l1 le_self_add (l1.le.trans h2)).trans (ih j (hj.trans_lt d1) ((hj.trans_lt d1).trans he) hx2 (l1.trans yε) l1.le l2) le_self_add A z hz

/-! ### Downwards: a finite set that shows the reach -/

/-- `f` keeps order, colours and the relation on `G` (one direction is enough), with values below `ε₀`. -/
structure Keeps (s : O) (G : Finset O) (f : O → O) : Prop where
  lt : ∀ g ∈ G, ∀ h ∈ G, g < h → f g < f h
  col : ∀ g ∈ G, f g % ω ^ s = g % ω ^ s
  rel : ∀ g ∈ G, ∀ h ∈ G, Rel s g h → Rel s (f g) (f h)
  eps : ∀ g ∈ G, f g < ε₀

theorem Keeps.sub {G H : Finset O} {f : O → O} (k : Keeps s G f) (h : H ⊆ G) : Keeps s H f :=
  ⟨fun g hg h' hh => k.lt g (h hg) h' (h hh), fun g hg => k.col g (h hg), fun g hg h' hh => k.rel g (h hg) h' (h hh), fun g hg => k.eps g (h hg)⟩

/-- `y`, `x = y + ω ^ l` and the end of the reach of `x` show the distance of `x` from `y`. -/
theorem step {y l : O} (hl : l < ε₀) {G : Finset O} {f : O → O} (k : Keeps s G f) (h0 : y ∈ G) (h1 : y + ω ^ l ∈ G) (h2 : y + ω ^ l + r s l ∈ G)
    (h3 : f (y + ω ^ l) + r s l ≤ f (y + ω ^ l + r s l)) : f y + ω ^ l ≤ f (y + ω ^ l) := by
  have yx : y < y + ω ^ l := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  have l1 := k.lt _ h0 _ h1 yx
  rcases cases_e s l with hs | ⟨i, rfl, hi⟩
  · -- inside a stretch the colour shows the distance
    have p : (ω : O) ^ s ≠ 0 := (opow_pos s omega0_pos).ne'
    have c0 := k.col _ h0
    have c1 := k.col _ h1
    have hy : y % ω ^ s + ω ^ l < ω ^ s := add_pow (mod_lt _ p) (pow_lt hs)
    have e1 : (y + ω ^ l) % ω ^ s = y % ω ^ s + ω ^ l := by
      conv_lhs => rw [← div_add_mod y (ω ^ s), add_assoc]
      rw [mul_add_mod_self, mod_eq_of_lt hy]
    rw [e1] at c1
    rw [← div_add_mod (f y) (ω ^ s), ← div_add_mod (f (y + ω ^ l)) (ω ^ s), c0, c1, add_assoc]
    have hq : f y / ω ^ s ≤ f (y + ω ^ l) / ω ^ s := (mul_le_iff_le_div p).1 ((mul_div_le _ _).trans l1.le)
    gcongr
  · obtain ⟨θ, l', hl'⟩ := last_exists (f (y + ω ^ (s + i))) (bot_le.trans_lt l1).ne'
    have sl : s ≤ l' := by
      rw [← mul_iff (θ := θ), ← hl', k.col _ h1]; exact mul_iff.2 le_self_add
    obtain ⟨j, rfl⟩ := exists_add_of_le sl
    have hj : j < ε₀ := le_add_self.trans_lt (last_lt hl' (k.eps _ h1))
    have h4 := ((rel_iff hl').1 (k.rel _ h1 _ h2 ((rel_iff rfl).2 ⟨le_self_add, le_rfl⟩))).2
    have h5 := le_of_add_le_add_left (h3.trans h4)
    rw [r_add, r_add] at h5
    have ij : i ≤ j := by
      by_contra c; exact absurd h5 (not_le.2 (ρ_mono (hi.trans_lt hl) (not_le.1 c)))
    rw [hl'] at l1 ⊢
    exact (add_le_add_right (pow_mono (add_le_add_right ij s)) _).trans (below_add l1)

theorem witness {e : O} (he : e < ε₀) : ∀ y : O, ∃ G : Finset O, y ∈ G ∧ y + ρ s e ∈ G ∧ (∀ g ∈ G, y ≤ g ∧ g ≤ y + ρ s e) ∧
    ∀ f : O → O, Keeps s G f → f y + ρ s e ≤ f (y + ρ s e) := by
  classical
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    intro y
    rcases eq_or_ne e 0 with rfl | e0
    · exact ⟨{y}, by simp, by simp [ρ_zero], by simp [ρ_zero], fun f _ => by rw [ρ_zero, add_zero, add_zero]⟩
    obtain ⟨l, e', l1, l2, -, q, -⟩ := dec (s := s) he e0
    obtain ⟨i, i1, i2⟩ : ∃ i < e, r s l = ρ s i := by
      rcases cases_e s l with h | ⟨i, rfl, hi⟩
      · exact ⟨0, pos_iff_ne_zero.2 e0, by rw [r_small h, ρ_zero]⟩
      · exact ⟨i, hi.trans_lt l1, r_add s i⟩
    obtain ⟨G, G0, G1, G2, G3⟩ := ih i i1 (i1.trans he) (y + ω ^ l)
    rw [← i2] at G1 G2 G3
    obtain ⟨H, H0, H1, H2, H3⟩ := ih e' l2 (l2.trans he) (y + ω ^ l + r s l)
    have yl : y ≤ y + ω ^ l := le_self_add
    have eq : y + ρ s e = y + ω ^ l + r s l + ρ s e' := by rw [q, ← add_assoc, ← add_assoc]
    rw [eq]
    refine ⟨insert y (G ∪ H), Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_union_right _ H1), ?_, ?_⟩
    · intro g hg
      rcases Finset.mem_insert.1 hg with rfl | hg
      · exact ⟨le_rfl, (le_self_add.trans le_self_add).trans le_self_add⟩
      rcases Finset.mem_union.1 hg with hg | hg
      · exact ⟨yl.trans (G2 g hg).1, (G2 g hg).2.trans le_self_add⟩
      · exact ⟨(yl.trans le_self_add).trans (H2 g hg).1, (H2 g hg).2⟩
    · intro f k
      have mG : G ⊆ insert y (G ∪ H) := fun g hg => Finset.mem_insert_of_mem (Finset.mem_union_left _ hg)
      have mH : H ⊆ insert y (G ∪ H) := fun g hg => Finset.mem_insert_of_mem (Finset.mem_union_right _ hg)
      have a1 := G3 f (k.sub mG)
      have a2 := H3 f (k.sub mH)
      have a3 := step (l1.trans he) k (Finset.mem_insert_self _ _) (mG G0) (mG G1) a1
      rw [q, ← add_assoc, ← add_assoc]
      exact (add_le_add_left ((add_le_add_left a3 _).trans a1) _).trans a2

theorem down {α β : O} (h : β < ε₀) (l : α ≤ β) (k : Copies s (Rel s) α β) : Rel s α β := by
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
  obtain ⟨i, i1, i2⟩ : ∃ i < ε₀, r s e = ρ s i := by
    rcases cases_e s e with h | ⟨i, rfl, hi⟩
    · exact ⟨0, bot_le.trans_lt eε, by rw [r_small h, ρ_zero]⟩
    · exact ⟨i, hi.trans_lt eε, r_add s i⟩
  obtain ⟨G, G0, G1, G2, G3⟩ := witness (s := s) i1 α
  rw [← i2] at G1 G2 G3
  let S : Finset O := insert θ G
  let q := S.equivFin
  obtain ⟨w, ⟨w1, wc, w2⟩, w3, w4⟩ := k (Fin S.card) (fun i => (q.symm i).1) fun i => by
    rcases Finset.mem_insert.1 (q.symm i).2 with h' | h'
    · rw [h']; exact hθ.trans l
    · exact (G2 _ h').2.trans_lt (not_le.1 hn)
  let f : O → O := fun x => if hx : x ∈ S then w (q ⟨x, hx⟩) else 0
  have hf : ∀ x (hx : x ∈ S), f x = w (q ⟨x, hx⟩) := fun x hx => dif_pos hx
  have f3 : ∀ x ∈ S, f x < α := fun x hx => by rw [hf x hx]; exact w3 _
  have K : Keeps s S f := by
    refine ⟨fun x hx y hy hxy => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx => (f3 x hx).trans αε⟩
    · rw [hf x hx, hf y hy, ← w1]; simpa using hxy
    · rw [hf x hx]; have := wc (q ⟨x, hx⟩); simpa using this.symm
    · rw [hf x hx, hf y hy, ← w2]; simpa using hxy
  have mθ : θ ∈ S := Finset.mem_insert_self _ _
  have mG : G ⊆ S := fun g hg => Finset.mem_insert_of_mem hg
  have fθ : f θ = θ := by rw [hf θ mθ, w4 _ (by simpa using hθ)]; simp
  have a1 := G3 f (K.sub mG)
  have m0 := mG G0
  have m1 := mG G1
  have m2 := f3 α m0
  rw [he] at a1 m0 m1 m2
  have := step eε K mθ m0 m1 a1
  rw [fθ] at this
  exact absurd m2 (not_lt.2 this)

/-- **The rule.** Below `ε₀` the relation `≤₁` over the order with the colours `x % ω ^ s` is `Rel s`. -/
theorem rule {R : O → O → Prop} (h : Res (fun x : O => x % ω ^ s) R) {α β : O} (hβ : β < ε₀) : R α β ↔ Rel s α β := by
  induction β using WellFoundedLT.induction generalizing α with
  | ind β ih =>
    have key : R α β ↔ α ≤ β ∧ Copies s (Rel s) α β := by
      rw [h α β]
      refine and_congr_right fun l => forall_congr' fun A => forall_congr' fun _ => forall_congr' fun z => forall_congr' fun hz => exists_congr fun w => ?_
      refine and_congr_left fun h2 => ?_
      exact sim_congr (fun a b => ih _ (hz b) ((hz b).trans hβ)) (fun a b => ih _ ((h2.1 b).trans_le l) (((h2.1 b).trans_le l).trans hβ))
    rw [key]
    constructor
    · exact fun ⟨l, k⟩ => down hβ l k
    · intro k
      refine ⟨k.le, ?_⟩
      rcases k with rfl | ⟨θ, e, h1, h2, h3⟩
      · exact copies_self _ _
      rcases cases_e s e with hs | ⟨i, rfl, hi⟩
      · rw [r_small hs, add_zero] at h3
        rw [le_antisymm h2 h3]; exact copies_self _ _
      · rw [r_add] at h3
        have hα := h2.trans_lt hβ
        exact up (hi.trans_lt (last_lt h1 hα)) h1 hα h2 h3

#print axioms rule
end LogicUnity.CrossRepo.RoadFoothillsRuleMod
