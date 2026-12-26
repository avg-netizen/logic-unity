import LogicUnity.CrossRepo.RoadFoothillsTerms

/-!
# Ten axioms for order, sums and `x ↦ ω ^ x`

`Calc` is the list for the ordinals below `ε₀`. `Base` is the same list with `x < ω ^ x` weakened to
`x ≤ ω ^ x` and `0 < ω ^ 0`; it is the list for ordinals with fixed points of `x ↦ ω ^ x`.
`soundAt`, `sound`: the ordinals below `ε_ o` satisfy `Base`, those below `ε₀` satisfy `Calc`. That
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
  zero_le' : ∀ x : N, 0 ≤ x
  add_assoc' : ∀ x y z : N, x + y + z = x + (y + z)
  add_zero' : ∀ x : N, x + 0 = x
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

theorem Base.e_pos' {N : Type*} [Base N] (x : N) : 0 < Base.e x := by
  rcases eq_or_lt_of_le (Base.zero_le' x) with h | h
  · rw [← h]; exact Base.e_zero_pos
  · exact Base.e_zero_pos.trans (Base.e_lt _ _ h)

/-- `0` is neutral on the left as well. -/
theorem Base.zero_add' {N : Type*} [Base N] (x : N) : 0 + x = x := by
  rcases eq_or_lt_of_le (Base.zero_le' x) with h | h
  · rw [← h, Base.add_zero']
  · have h1 := Base.absorb (0 : N) (Base.lead x) (Base.e_pos' _)
    rw [← Base.add_sub' _ _ (Base.lead_spec x h).1, ← Base.add_assoc', h1]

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
    zero_le' := fun x => Subtype.coe_le_coe.1 (zero_le (a := x.1))
    add_assoc' := fun x y z => Subtype.ext (add_assoc x.1 y.1 z.1)
    add_zero' := fun x => Subtype.ext (add_zero x.1)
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
