import LogicUnity.CrossRepo.RoadFoothillsTerms

/-!
# Eight axioms for order, sums and `x ↦ ω ^ x`

`Calc` is the list for the ordinals below `ε₀`: a linear order with eight axioms. `Base` is the same list with `x < ω ^ x` weakened to
`x ≤ ω ^ x` and `0 < ω ^ 0`; it is the list for ordinals with fixed points of `x ↦ ω ^ x`.
That `0` is least and neutral on both sides follows (`Base.zero_le'`, `Base.add_zero'`,
`Base.zero_add'`). `soundAt`, `sound`: the ordinals below `ε_ o` satisfy `Base`, those below `ε₀` satisfy `Calc`. That
the lists prove every universal statement that is true there is in `RoadFoothillsComplete`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsCalculus

open Ordinal

/-- The list with fixed points. `e x` stands for `ω ^ x`, `sub y x` for the rest of `y` after `x`, `lead x` for its
leading exponent. -/
class Base (N : Type*) extends LinearOrder N, Zero N, Add N where
  e : N → N
  sub : N → N → N
  lead : N → N
  add_assoc' : ∀ x y z : N, x + y + z = x + (y + z)
  add_lt' : ∀ x y z : N, y < z → x + y < x + z
  add_sub' : ∀ x y : N, x ≤ y → x + sub y x = y
  e_lt : ∀ x y : N, x < y → e x < e y
  absorb : ∀ x y : N, x < e y → x + e y = e y
  le_e : ∀ x : N, x ≤ e x
  e_zero_pos : (0 : N) < e 0
  lead_spec : ∀ x : N, 0 < x → e (lead x) ≤ x ∧ x < e (lead x + e 0)
  comm : ∀ x y p : N, x < e (p + e 0) → y < e (p + e 0) → x + y + e p = y + x + e p

/-- The list for `ε₀`: `x < ω ^ x`. (Then `le_e` and `e_zero_pos` follow and can be left out.) -/
class Calc (N : Type*) extends Base N where
  lt_e : ∀ x : N, x < e x

/-! ### That `0` is neutral and least follows -/

namespace Base
variable {N : Type*} [Base N]

theorem cancel' {x y z : N} (h : x + y = x + z) : y = z := by
  rcases lt_trichotomy y z with k | k | k
  · exact absurd h (add_lt' x _ _ k).ne
  · exact k
  · exact absurd h (add_lt' x _ _ k).ne'

/-- If `i + i = i`, then `i` is neutral on the left. -/
theorem idem {i : N} (h : i + i = i) (y : N) : i + y = y :=
  cancel' (x := i) (by rw [← add_assoc', h])

theorem self_sub (x : N) : x + sub x x = x := add_sub' x x le_rfl

theorem self_sub_add (x y : N) : sub x x + y = y :=
  cancel' (x := x) (by rw [← add_assoc', self_sub])

theorem e_zero_idem : (e 0 : N) + e 0 ≠ e 0 := by
  intro h
  obtain ⟨h1, h2⟩ := lead_spec (e (e 0 : N)) (e_zero_pos.trans (e_lt _ _ e_zero_pos))
  rcases lt_trichotomy (lead (e (e 0 : N))) (e 0) with k | k | k
  · rw [absorb _ _ k] at h2; exact lt_irrefl _ h2
  · rw [k, h] at h2; exact lt_irrefl _ h2
  · exact lt_irrefl _ ((e_lt _ _ k).trans_le h1)

/-- `x + 0 = x` for `x = ω ^ 0`. -/
theorem e_zero_add_zero : (e 0 : N) + 0 = e 0 := by
  have key : ¬ (e 0 : N) + 0 < e 0 := fun h => by
    have h1 := absorb _ _ h
    rw [add_assoc', absorb _ _ e_zero_pos] at h1
    exact e_zero_idem h1
  rcases lt_trichotomy (sub (e 0 : N) (e 0)) 0 with k | k | k
  · -- `ω ^ 0 < ω ^ 0 + 0 < ω ^ 0 + ω ^ 0`
    exfalso
    have h1 := add_lt' (e 0 : N) _ _ k
    rw [self_sub] at h1
    have h2 := add_lt' (e 0 : N) _ _ e_zero_pos
    have h3 := e_lt _ _ h1
    have h4 := comm (e ((e 0 : N) + 0)) (e (e 0)) (e 0) (e_lt _ _ h2) (e_lt _ _ (h1.trans h2))
    rw [absorb _ _ h3, add_assoc'] at h4
    have h5 := idem (cancel' h4)
    have h6 : (e 0 : N) + e (e 0) = e (e 0) := absorb _ _ (e_lt _ _ e_zero_pos)
    refine e_zero_idem (N := N) ?_
    calc (e 0 : N) + e 0 = e 0 + (e (e 0) + e 0) := by rw [h5]
      _ = e 0 := by rw [← add_assoc', h6, h5]
  · conv_rhs => rw [← self_sub (e 0 : N), k]
  · exact absurd (by have := add_lt' (e 0 : N) _ _ k; rwa [self_sub] at this) key

/-- `0` is neutral on the left. -/
theorem zero_add' (x : N) : 0 + x = x :=
  cancel' (x := e 0) (by rw [← add_assoc', e_zero_add_zero])

/-- Nothing below `0` is neutral on the left. -/
theorem neutral_nonneg {s : N} (h : ∀ y, s + y = y) : 0 ≤ s := by
  by_contra hs
  have h1 := add_lt' (e 0 : N) _ _ (not_le.1 hs)
  rw [e_zero_add_zero] at h1
  have h2 := absorb _ _ h1
  rw [add_assoc', h] at h2
  exact e_zero_idem h2

theorem add_zero_le (x : N) : x + 0 ≤ x := by
  rcases eq_or_lt_of_le (neutral_nonneg (self_sub_add x)) with k | k
  · conv_rhs => rw [← self_sub x, ← k]
  · have := add_lt' x _ _ k; rw [self_sub] at this; exact this.le

/-- `0` is the least point. -/
theorem zero_le' (n : N) : 0 ≤ n := by
  by_contra hn
  have hn := not_le.1 hn
  have h1 := add_sub' n 0 hn.le
  set k := sub 0 n
  have hk : 0 < k := by
    by_contra h
    rcases eq_or_lt_of_le (not_lt.1 h) with h | h
    · rw [h] at h1; exact absurd (h1 ▸ add_zero_le n) (not_le.2 hn)
    · have := add_lt' n _ _ h
      rw [h1] at this; exact absurd (this.trans_le (add_zero_le n)) (not_lt.2 hn.le)
  obtain ⟨h2, -⟩ := lead_spec k hk
  set l := lead k
  have h3 : e l < 0 := by
    refine lt_of_le_of_lt (not_lt.1 fun h => ?_) hn
    have h4 := add_sub' _ _ h2
    rw [← h4, ← add_assoc', absorb _ _ h, h4] at h1
    exact hk.ne' h1
  have h5 := (add_lt' l _ _ h3).trans_le (add_zero_le l)
  rcases eq_or_lt_of_le (le_e l) with h | h
  · rw [← h] at h5
    have h6 := absorb (l + l) l (by rw [← h]; exact h5)
    rw [← h, add_assoc'] at h6
    exact absurd (add_lt' l _ _ h5) (not_lt.2 (by rw [h6]; exact h5.le))
  · rw [absorb _ _ h] at h5; exact lt_asymm h h5

/-- `0` is neutral on the right. -/
theorem add_zero' (x : N) : x + 0 = x := by
  have hs := self_sub_add x
  rcases eq_or_lt_of_le (zero_le' (sub x x)) with k | k
  · conv_rhs => rw [← self_sub x, ← k]
  exfalso
  set s := sub x x
  have h1 : (e 0 : N) ≤ s := by
    refine le_trans ?_ (lead_spec s k).1
    rcases eq_or_lt_of_le (zero_le' (lead s)) with h | h
    · rw [← h]
    · exact (e_lt _ _ h).le
  have h2 := add_sub' _ _ h1
  set r := sub s (e 0)
  have h3 : r + e 0 = 0 := by
    have h4 : (r + e 0) + (r + e 0) = r + e 0 := by
      rw [add_assoc', ← add_assoc' (e 0) r, h2, hs]
    have h5 := idem h4 0
    rwa [add_assoc', e_zero_add_zero] at h5
  rcases lt_or_ge r (e 0) with h | h
  · rw [absorb _ _ h] at h3; exact e_zero_pos.ne' h3
  · have h6 := add_sub' _ _ h
    rw [← h6, add_assoc'] at h3
    have h7 : (e 0 : N) + 0 ≤ e 0 + (sub r (e 0) + e 0) := by
      rcases eq_or_lt_of_le (zero_le' (sub r (e 0) + e 0)) with h | h
      · rw [← h]
      · exact (add_lt' _ _ _ h).le
    rw [h3, e_zero_add_zero] at h7
    exact absurd e_zero_pos (not_lt.2 h7)

theorem e_pos' (x : N) : 0 < e x := by
  rcases eq_or_lt_of_le (zero_le' x) with h | h
  · rw [← h]; exact e_zero_pos
  · exact e_zero_pos.trans (e_lt _ _ h)

end Base

theorem absorb_ord {x y : Ordinal.{0}} (h : x < ω ^ y) : x + ω ^ y = ω ^ y := add_omega0_opow h

theorem absorb_mul {r p : Ordinal.{0}} (h : r < ω ^ p) (b : ℕ) :
    r + ω ^ p * ((b + 1 : ℕ) : Ordinal.{0}) = ω ^ p * ((b + 1 : ℕ) : Ordinal.{0}) := by
  have : ((b + 1 : ℕ) : Ordinal.{0}) = 1 + b := by rw [add_comm b 1]; push_cast; rfl
  rw [this, mul_add, mul_one, ← add_assoc, absorb_ord h]

theorem comm_ord {x y p : Ordinal.{0}} (hx : x < ω ^ (p + 1)) (hy : y < ω ^ (p + 1)) :
    x + y + ω ^ p = y + x + ω ^ p := by
  have h0 : ω ^ p ≠ 0 := (opow_pos _ omega0_pos).ne'
  have key : ∀ {x y : Ordinal.{0}}, x < ω ^ (p + 1) → y < ω ^ (p + 1) → ∃ a b : ℕ,
      x / ω ^ p = a ∧ y / ω ^ p = b ∧
        x + y + ω ^ p = ω ^ p * ((a + b + 1 : ℕ) : Ordinal.{0}) := by
    intro x y hx hy
    rw [opow_add, opow_one] at hx hy
    obtain ⟨a, ha⟩ := lt_omega0.1 ((lt_mul_iff_div_lt h0).1 hx)
    obtain ⟨b, hb⟩ := lt_omega0.1 ((lt_mul_iff_div_lt h0).1 hy)
    refine ⟨a, b, ha, hb, ?_⟩
    have ey : y + ω ^ p = ω ^ p * ((b + 1 : ℕ) : Ordinal.{0}) := by
      conv_lhs => rw [← div_add_mod y (ω ^ p), hb]
      rw [add_assoc, absorb_ord (mod_lt y h0), Nat.cast_succ, mul_add, mul_one]
    rw [add_assoc, ey]
    conv_lhs => rw [← div_add_mod x (ω ^ p), ha]
    rw [add_assoc, absorb_mul (mod_lt x h0), ← mul_add, ← Nat.cast_add, Nat.add_assoc]
  obtain ⟨a, b, ha, hb, h1⟩ := key hx hy
  obtain ⟨b', a', hb', ha', h2⟩ := key hy hx
  have e1 : a = a' := by exact_mod_cast ha.symm.trans ha'
  have e2 : b = b' := by exact_mod_cast hb.symm.trans hb'
  rw [h1, h2, ← e1, ← e2, Nat.add_comm a b]

theorem lt_opow_self {x : Ordinal.{0}} (h : x < ε_ 0) : x < ω ^ x := by
  refine lt_of_le_of_ne (right_le_opow x one_lt_omega0) fun he => ?_
  exact absurd h (not_lt.2 (epsilon_zero_le_of_omega0_opow_le he.symm.le))

/-- **The list with fixed points is true below `ε_ o`.** -/
noncomputable instance soundAt (o : Ordinal.{0}) : Base (Set.Iio (ε_ o)) := by
  have hpow : ∀ x < ε_ o, ω ^ x < ε_ o := fun x hx => by
    rw [← omega0_opow_epsilon o]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hx
  have hadd : ∀ x < ε_ o, ∀ y < ε_ o, x + y < ε_ o :=
    fun x hx y hy => by
      have h := isPrincipal_add_omega0_opow (ε_ o)
      rw [omega0_opow_epsilon] at h
      exact h hx hy
  exact
  { (inferInstance : LinearOrder (Set.Iio (ε_ o))) with
    zero := ⟨0, omega0_pos.trans (omega0_lt_epsilon o)⟩
    add := fun x y => ⟨x.1 + y.1, hadd _ x.2 _ y.2⟩
    e := fun x => ⟨ω ^ x.1, hpow _ x.2⟩
    sub := fun y x => ⟨y.1 - x.1, (Ordinal.sub_le_self _ _).trans_lt y.2⟩
    lead := fun x => ⟨log ω x.1, (log_le_self _ _).trans_lt x.2⟩
    add_assoc' := fun x y z => Subtype.ext (add_assoc x.1 y.1 z.1)
    add_lt' := fun x y z h => (add_lt_add_iff_left x.1).2 h
    add_sub' := fun x y h => Subtype.ext (Ordinal.add_sub_cancel_of_le h)
    e_lt := fun x y h => (opow_lt_opow_iff_right one_lt_omega0).2 h
    absorb := fun x y h => Subtype.ext (absorb_ord h)
    le_e := fun x => right_le_opow x.1 one_lt_omega0
    e_zero_pos := opow_pos _ omega0_pos
    lead_spec := fun x h => by
      have h0 : x.1 ≠ 0 := ne_of_gt (show (0 : Ordinal.{0}) < x.1 from h)
      refine ⟨opow_log_le_self ω h0, ?_⟩
      change x.1 < ω ^ (log ω x.1 + ω ^ (0 : Ordinal.{0}))
      rw [opow_zero]; exact lt_opow_succ_log_self one_lt_omega0 x.1
    comm := fun x y p hx hy => by
      have hx' : x.1 < ω ^ (p.1 + ω ^ (0 : Ordinal.{0})) := hx
      have hy' : y.1 < ω ^ (p.1 + ω ^ (0 : Ordinal.{0})) := hy
      rw [opow_zero] at hx' hy'
      exact Subtype.ext (comm_ord hx' hy') }

/-- **The list is true below `ε₀`.** -/
noncomputable instance sound : Calc (Set.Iio (ε_ (0 : Ordinal.{0}))) :=
  { soundAt 0 with lt_e := fun x => lt_opow_self x.2 }

end LogicUnity.CrossRepo.RoadFoothillsCalculus

#print axioms LogicUnity.CrossRepo.RoadFoothillsCalculus.sound
