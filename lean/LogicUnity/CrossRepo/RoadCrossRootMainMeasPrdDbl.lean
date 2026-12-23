import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinMul
import Mathlib.SetTheory.Ordinal.CantorNormalForm

/-!
# A function of ordinals that keeps order and products, but not sums

* `Dd x`: all coefficients of the Cantor normal form of x are doubled.
* `Ch x`: all coefficients except the first one are doubled: ω^a·n + z ↦ ω^a·n + Dd z.
* `Ch_strict`: `Ch` is increasing. `Ch_mul`: **Ch (x·y) = Ch x · Ch y**. It fixes the powers of ω and the finite ordinals. Ch (ω + 1) = ω + 2, so it does not keep sums.

So addition cannot be defined from order and multiplication together with relations of powers of ω (`MainMeasPrdNeed`).
-/

namespace LogicUnity.CrossRepo.MainMeasPrd
open Ordinal Set
open LogicUnity.CrossRepo.MainMeasFin (lead_mul)

set_option autoImplicit false

universe u

/-- Every ordinal is reached by adding larger terms in front. -/
theorem cnf_ind {P : Ordinal.{u} → Prop} (h0 : P 0) (hs : ∀ (e : Ordinal.{u}) (n : ℕ) (z : Ordinal.{u}), n ≠ 0 → z < ω ^ e → P z → P (ω ^ e * n + z))
    (x : Ordinal.{u}) : P x := by
  refine Ordinal.CNF.rec ω h0 (fun o ho ih => ?_) x
  obtain ⟨n, hn⟩ := lt_omega0.mp (div_opow_log_lt o one_lt_omega0)
  have n0 : n ≠ 0 := by
    rintro rfl
    have := div_opow_log_pos ω ho
    rw [hn, Nat.cast_zero] at this; exact lt_irrefl _ this
  have := hs (log ω o) n _ n0 (mod_lt o (opow_ne_zero _ omega0_ne_zero)) ih
  rwa [← hn, div_add_mod] at this

theorem term_bd {e f a : Ordinal.{u}} (n : ℕ) (ha : a < ω ^ f) (l : f < e) : ω ^ f * n + a < ω ^ e := by
  have h1 : ω ^ f * (n : Ordinal.{u}) + a < ω ^ (f + 1) := by
    rw [opow_add, opow_one]
    calc ω ^ f * (n : Ordinal.{u}) + a < ω ^ f * n + ω ^ f := (add_lt_add_iff_left _).mpr ha
      _ = ω ^ f * ((n + 1 : ℕ) : Ordinal.{u}) := by rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      _ < ω ^ f * ω := (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).mpr (natCast_lt_omega0 _)
  exact h1.trans_le (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt l))

theorem pow_le_term {e z : Ordinal.{u}} {n : ℕ} (hn : n ≠ 0) : ω ^ e ≤ ω ^ e * n + z :=
  (le_mul_of_one_le_right' (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)).trans le_self_add

/-- Leading terms decide the order. -/
theorem step_of {e f z w : Ordinal.{u}} {n m : ℕ} (hz : z < ω ^ e) (hm : m ≠ 0) (H : e < f ∨ (e = f ∧ (n < m ∨ (n = m ∧ z < w)))) :
    ω ^ e * n + z < ω ^ f * m + w := by
  rcases H with l | ⟨rfl, l | ⟨rfl, l⟩⟩
  · exact (term_bd n hz l).trans_le (pow_le_term hm)
  · calc ω ^ e * (n : Ordinal.{u}) + z < ω ^ e * n + ω ^ e := (add_lt_add_iff_left _).mpr hz
      _ = ω ^ e * ((n + 1 : ℕ) : Ordinal.{u}) := by rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      _ ≤ ω ^ e * m := mul_le_mul_right (by exact_mod_cast l) _
      _ ≤ _ := le_self_add
  · exact (add_lt_add_iff_left _).mpr l

theorem step_lt {e f z w : Ordinal.{u}} {n m : ℕ} (hz : z < ω ^ e) (hw : w < ω ^ f) (hn : n ≠ 0) (hm : m ≠ 0) :
    ω ^ e * n + z < ω ^ f * m + w ↔ e < f ∨ (e = f ∧ (n < m ∨ (n = m ∧ z < w))) := by
  refine ⟨fun l => ?_, step_of hz hm⟩
  rcases lt_trichotomy e f with c | c | c
  · exact .inl c
  · refine .inr ⟨c, ?_⟩
    rcases lt_trichotomy n m with d | d | d
    · exact .inl d
    · refine .inr ⟨d, ?_⟩
      subst c d
      exact (add_lt_add_iff_left _).mp l
    · exact absurd l (step_of hw hn (.inr ⟨c.symm, .inl d⟩)).le.not_gt
  · exact absurd l (step_of hw hn (.inl c)).le.not_gt

/-- **All coefficients are doubled.** -/
noncomputable def Dd (x : Ordinal.{u}) : Ordinal.{u} := Ordinal.CNF.rec ω 0 (fun o _ IH => ω ^ log ω o * (o / ω ^ log ω o * 2) + IH) x

/-- **All coefficients except the first one are doubled.** -/
noncomputable def Ch (x : Ordinal.{u}) : Ordinal.{u} := if x = 0 then 0 else ω ^ log ω x * (x / ω ^ log ω x) + Dd (x % ω ^ log ω x)

theorem Dd_zero : Dd 0 = 0 := Ordinal.CNF.rec_zero ω _ _
theorem Ch_zero : Ch 0 = 0 := if_pos rfl

theorem term_log {e z : Ordinal.{u}} {n : ℕ} (hn : n ≠ 0) (hz : z < ω ^ e) : ω ^ e * n + z ≠ 0 ∧ log ω (ω ^ e * n + z) = e ∧
    (ω ^ e * n + z) / ω ^ e = n ∧ (ω ^ e * n + z) % ω ^ e = z := by
  have n0 : (n : Ordinal.{u}) ≠ 0 := by exact_mod_cast hn
  have p : ω ^ e ≠ (0 : Ordinal.{u}) := opow_ne_zero _ omega0_ne_zero
  refine ⟨((opow_pos _ omega0_pos).trans_le (pow_le_term hn)).ne', ?_, ?_, ?_⟩
  · rw [log_opow_mul_add one_lt_omega0 n0 hz, log_eq_zero (natCast_lt_omega0 n), add_zero]
  · rw [mul_add_div _ p, div_eq_zero_of_lt hz, add_zero]
  · rw [mul_add_mod_self, mod_eq_of_lt hz]

theorem Dd_step {e z : Ordinal.{u}} {n : ℕ} (hn : n ≠ 0) (hz : z < ω ^ e) : Dd (ω ^ e * n + z) = ω ^ e * ((n * 2 : ℕ) : Ordinal.{u}) + Dd z := by
  obtain ⟨h0, h1, h2, h3⟩ := term_log hn hz
  rw [Dd, Ordinal.CNF.rec_pos ω h0, h1, h2, h3, Ordinal.natCast_mul, Nat.cast_ofNat]; rfl

theorem Ch_step {e z : Ordinal.{u}} {n : ℕ} (hn : n ≠ 0) (hz : z < ω ^ e) : Ch (ω ^ e * n + z) = ω ^ e * n + Dd z := by
  obtain ⟨h0, h1, h2, h3⟩ := term_log hn hz
  rw [Ch, if_neg h0, h1, h2, h3]

theorem Dd_bd (x : Ordinal.{u}) : ∀ e : Ordinal.{u}, x < ω ^ e → Dd x < ω ^ e := by
  refine cnf_ind (P := fun x => ∀ e : Ordinal.{u}, x < ω ^ e → Dd x < ω ^ e) (fun e _ => by rw [Dd_zero]; exact opow_pos _ omega0_pos) (fun f n z hn hz ih e l => ?_) x
  rw [Dd_step hn hz]
  exact term_bd _ (ih f hz) ((opow_lt_opow_iff_right one_lt_omega0).mp ((pow_le_term hn).trans_lt l))

theorem two_ne {n : ℕ} (hn : n ≠ 0) : n * 2 ≠ 0 := by omega

theorem Dd_strict : StrictMono Dd.{u} := by
  intro x
  refine cnf_ind (P := fun x => ∀ y, x < y → Dd x < Dd y) (fun y => ?_) (fun e n z hn hz ih y => ?_) x
  · refine cnf_ind (P := fun y => 0 < y → Dd 0 < Dd y) (fun l => absurd l (lt_irrefl _)) (fun f m w hm hw _ _ => ?_) y
    rw [Dd_zero, Dd_step hm hw]
    exact (opow_pos _ omega0_pos).trans_le (pow_le_term (two_ne hm))
  · refine cnf_ind (P := fun y => ω ^ e * n + z < y → Dd (ω ^ e * n + z) < Dd y) (fun l => absurd l not_lt_zero) (fun f m w hm hw _ l => ?_) y
    rw [Dd_step hn hz, Dd_step hm hw]
    rw [step_lt hz hw hn hm] at l
    refine step_of (Dd_bd z e hz) (two_ne hm) (l.imp id fun ⟨c, l⟩ => ⟨c, l.imp (fun l => by omega) fun ⟨d, l⟩ => ⟨by rw [d], ih _ l⟩⟩)

/-- **`Ch` is increasing.** -/
theorem Ch_strict : StrictMono Ch.{u} := by
  intro x
  refine cnf_ind (P := fun x => ∀ y, x < y → Ch x < Ch y) (fun y => ?_) (fun e n z hn hz _ y => ?_) x
  · refine cnf_ind (P := fun y => 0 < y → Ch 0 < Ch y) (fun l => absurd l (lt_irrefl _)) (fun f m w hm hw _ _ => ?_) y
    rw [Ch_zero, Ch_step hm hw]
    exact (opow_pos _ omega0_pos).trans_le (pow_le_term hm)
  · refine cnf_ind (P := fun y => ω ^ e * n + z < y → Ch (ω ^ e * n + z) < Ch y) (fun l => absurd l not_lt_zero) (fun f m w hm hw _ l => ?_) y
    rw [Ch_step hn hz, Ch_step hm hw]
    rw [step_lt hz hw hn hm] at l
    exact step_of (Dd_bd z e hz) hm (l.imp id fun ⟨c, l⟩ => ⟨c, l.imp id fun ⟨d, l⟩ => ⟨d, Dd_strict l⟩⟩)

/-! ### Products -/

/-- Multiplication by a finite number multiplies the first coefficient. -/
theorem mul_nat {a z : Ordinal.{u}} {n : ℕ} (hn : n ≠ 0) (hz : z < ω ^ a) : ∀ {m : ℕ}, m ≠ 0 →
    (ω ^ a * (n : Ordinal.{u}) + z) * m = ω ^ a * ((n * m : ℕ) : Ordinal.{u}) + z
  | 0, h => absurd rfl h
  | 1, _ => by rw [Nat.cast_one, mul_one, Nat.mul_one]
  | m+2, _ => by
    rw [show ((m + 2 : ℕ) : Ordinal.{u}) = ((m + 1 : ℕ) : Ordinal.{u}) + 1 by push_cast; rw [add_assoc, one_add_one_eq_two], mul_add, mul_one,
      mul_nat hn hz (Nat.succ_ne_zero m), add_assoc, ← add_assoc z, add_of_omega0_opow_le hz (le_mul_of_one_le_right' (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)),
      ← add_assoc, ← mul_add, ← Nat.cast_add, show n * (m + 1) + n = n * (m + 2) by ring]

theorem mul_pow' {a b z : Ordinal.{u}} {n : ℕ} (hn : n ≠ 0) (hz : z < ω ^ a) (hb : b ≠ 0) : (ω ^ a * (n : Ordinal.{u}) + z) * ω ^ b = ω ^ (a + b) :=
  lead_mul hb (pow_le_term hn) (term_bd n hz (Order.lt_add_one_iff.mpr le_rfl))

/-- A product, one term of the second factor at a time. -/
theorem mul_term {a b z w : Ordinal.{u}} {n m : ℕ} (hn : n ≠ 0) (hz : z < ω ^ a) (hb : b ≠ 0) (hw : w < ω ^ b) :
    (ω ^ a * (n : Ordinal.{u}) + z) * (ω ^ b * m + w) = ω ^ (a + b) * m + (ω ^ a * n + z) * w ∧ (ω ^ a * (n : Ordinal.{u}) + z) * w < ω ^ (a + b) := by
  constructor
  · rw [mul_add, ← mul_assoc, mul_pow' hn hz hb]
  · rw [← mul_pow' hn hz hb]
    exact (mul_lt_mul_iff_right₀ ((opow_pos _ omega0_pos).trans_le (pow_le_term hn))).mpr hw

theorem Dd_mul {a z : Ordinal.{u}} {n : ℕ} (hn : n ≠ 0) (hz : z < ω ^ a) (y : Ordinal.{u}) : Dd ((ω ^ a * n + z) * y) = Ch (ω ^ a * n + z) * Dd y := by
  refine cnf_ind (P := fun y => Dd ((ω ^ a * n + z) * y) = Ch (ω ^ a * n + z) * Dd y) ?_ (fun b m w hm hw ih => ?_) y
  · rw [mul_zero, Dd_zero, mul_zero]
  · have dz := Dd_bd z a hz
    by_cases hb : b = 0
    · subst hb
      rw [opow_zero, Order.lt_one_iff] at hw
      subst hw
      rw [Dd_step hm (opow_pos _ omega0_pos), opow_zero, one_mul, one_mul, Dd_zero, add_zero, add_zero, mul_nat hn hz hm, Dd_step (Nat.mul_ne_zero hn hm) hz,
        Ch_step hn hz, mul_nat hn dz (two_ne hm), Nat.mul_assoc]
    · obtain ⟨e, l⟩ := mul_term (m := m) hn hz hb hw
      rw [e, Dd_step hm l, ih, Dd_step hm hw, Ch_step hn hz, (mul_term hn dz hb (Dd_bd w b hw)).1]

/-- **`Ch` keeps products.** -/
theorem Ch_mul (x y : Ordinal.{u}) : Ch (x * y) = Ch x * Ch y := by
  refine cnf_ind (P := fun x => Ch (x * y) = Ch x * Ch y) (by rw [zero_mul, Ch_zero, zero_mul]) (fun a n z hn hz _ => ?_) x
  have dz := Dd_bd z a hz
  refine cnf_ind (P := fun y => Ch ((ω ^ a * n + z) * y) = Ch (ω ^ a * n + z) * Ch y) (by rw [mul_zero, Ch_zero, mul_zero]) (fun b m w hm hw _ => ?_) y
  by_cases hb : b = 0
  · subst hb
    rw [opow_zero, Order.lt_one_iff] at hw
    subst hw
    rw [Ch_step hm (opow_pos _ omega0_pos), opow_zero, one_mul, Dd_zero, add_zero, mul_nat hn hz hm, Ch_step (Nat.mul_ne_zero hn hm) hz,
      Ch_step hn hz, mul_nat hn dz hm]
  · obtain ⟨e, l⟩ := mul_term (m := m) hn hz hb hw
    rw [e, Ch_step hm l, Dd_mul hn hz, Ch_step hm hw, Ch_step hn hz, (mul_term hn dz hb (Dd_bd w b hw)).1]

/-! ### One more power in front -/

theorem pow_split {e z : Ordinal.{u}} (l : ω ^ e ≤ z) (l' : z < ω ^ (e + 1)) : ∃ (k : ℕ) (w : Ordinal.{u}), k ≠ 0 ∧ w < ω ^ e ∧ z = ω ^ e * k + w := by
  have p : ω ^ e ≠ (0 : Ordinal.{u}) := opow_ne_zero _ omega0_ne_zero
  have b : z / ω ^ e < ω := by
    rw [← lt_mul_iff_div_lt p]; rwa [opow_add, opow_one] at l'
  obtain ⟨k, hk⟩ := lt_omega0.mp b
  refine ⟨k, z % ω ^ e, ?_, mod_lt _ p, by rw [← hk, div_add_mod]⟩
  rintro rfl
  have e1 := div_add_mod z (ω ^ e)
  rw [hk, Nat.cast_zero, mul_zero, zero_add] at e1
  exact absurd (mod_lt z p) (not_lt.mpr (e1.symm ▸ l))

theorem pow_front (e : Ordinal.{u}) (k : ℕ) (w : Ordinal.{u}) : ω ^ e + (ω ^ e * k + w) = ω ^ e * ((k + 1 : ℕ) : Ordinal.{u}) + w := by
  rw [Nat.add_comm, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc]

theorem pow_plus {e z : Ordinal.{u}} : ω ^ e + z = ω ^ e * ((1 : ℕ) : Ordinal.{u}) + z := by rw [Nat.cast_one, mul_one]

theorem Dd_front {e z : Ordinal.{u}} (l : z < ω ^ (e + 1)) : Dd (ω ^ e + z) = ω ^ e + (ω ^ e + Dd z) := by
  by_cases c : z < ω ^ e
  · rw [pow_plus, Dd_step one_ne_zero c, pow_plus (z := Dd z), pow_front, show 1 * 2 = 1 + 1 from rfl]
  · obtain ⟨k, w, hk, hw, rfl⟩ := pow_split (not_lt.mp c) l
    rw [pow_front, Dd_step (Nat.succ_ne_zero k) hw, Dd_step hk hw, pow_front, pow_front]
    rw [show (k + 1) * 2 = k * 2 + 1 + 1 by ring]

theorem Ch_front {e z : Ordinal.{u}} (l : z < ω ^ e) : Ch (ω ^ e + z) = ω ^ e + Dd z := by
  rw [pow_plus, Ch_step one_ne_zero l, ← pow_plus]

theorem Ch_front' {e z : Ordinal.{u}} (l : ω ^ e ≤ z) (l' : z < ω ^ (e + 1)) : Ch (ω ^ e + z) = ω ^ e + Ch z := by
  obtain ⟨k, w, hk, hw, rfl⟩ := pow_split l l'
  rw [pow_front, Ch_step (Nat.succ_ne_zero k) hw, Ch_step hk hw, pow_front]

theorem Ch_pow (e : Ordinal.{u}) : Ch (ω ^ e) = ω ^ e := by
  have := Ch_front (e := e) (opow_pos _ omega0_pos)
  rwa [Dd_zero, add_zero] at this

end LogicUnity.CrossRepo.MainMeasPrd
