import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
# Ordinals that agree up to ω^k

`E k a b`: a and b have the same remainder modulo ω^k, and both or neither are below ω^k.
`E_add`: this is compatible with sums. `E_split`: if a = a₁ + a₂ and E (k+1) a b, then b = b₁ + b₂ with
E k a₁ b₁ and E k a₂ b₂. `extend`: for families t, t' of ordinals with E (k+1) for all differences, a new
point on one side has a partner on the other side with E k for all differences.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Ordinal

set_option autoImplicit false

universe u v

/-- ω^k. -/
noncomputable def W (k : ℕ) : Ordinal.{u} := ω ^ k

theorem W_pos (k : ℕ) : 0 < W.{u} k := pow_pos omega0_pos k
theorem W_ne (k : ℕ) : W.{u} k ≠ 0 := (W_pos k).ne'
theorem W_succ (k : ℕ) : W.{u} (k+1) = W k * ω := pow_succ _ _

theorem W_dvd {k l : ℕ} (h : k ≤ l) : W.{u} k ∣ W l := pow_dvd_pow _ h

theorem W_le {k l : ℕ} (h : k ≤ l) : W.{u} k ≤ W l := Ordinal.le_of_dvd (W_ne l) (W_dvd h)

/-- Equality up to ω^k. -/
def E (k : ℕ) (a b : Ordinal.{u}) : Prop := a % W k = b % W k ∧ (a < W k ↔ b < W k)

variable {k : ℕ} {a b c a' b' : Ordinal.{u}}

theorem E.refl (k : ℕ) (a : Ordinal.{u}) : E k a a := ⟨rfl, Iff.rfl⟩
theorem E.symm (h : E k a b) : E k b a := ⟨h.1.symm, h.2.symm⟩

theorem E.eq_of_lt (h : E k a b) (l : a < W k) : a = b := by
  have := h.1
  rwa [mod_eq_of_lt l, mod_eq_of_lt (h.2.mp l)] at this

theorem E.zero (h : E k a b) : a = 0 ↔ b = 0 :=
  ⟨fun e => (h.eq_of_lt (e ▸ W_pos k)).symm.trans e, fun e => (h.symm.eq_of_lt (e ▸ W_pos k)).symm.trans e⟩

theorem E.mono {l : ℕ} (hk : k ≤ l) (h : E l a b) : E k a b := by
  refine ⟨?_, ?_⟩
  · rw [← mod_mod_of_dvd a (W_dvd hk), ← mod_mod_of_dvd b (W_dvd hk), h.1]
  · constructor
    · intro m; rw [← h.eq_of_lt (m.trans_le (W_le hk))]; exact m
    · intro m; rw [← h.symm.eq_of_lt (m.trans_le (W_le hk))]; exact m

/-- A remainder is absorbed by a nonzero multiple of ω^k. -/
theorem absorb {r : Ordinal.{u}} (hr : r < W k) (h : W k ≤ c) : r + c = c := by
  have p : IsPrincipal (· + ·) (W.{u} k) := by
    have := isPrincipal_add_omega0_opow (k : Ordinal.{u})
    rwa [opow_natCast] at this
  exact p.add_eq_right_of_le hr h

theorem mod_add (h : W k ≤ b) : (a + b) % W k = b % W k := by
  conv_lhs => rw [← div_add_mod a (W k), add_assoc, absorb (mod_lt _ (W_ne k)) h]
  rw [mul_add_mod_self]

theorem mod_add_lt (h : b < W k) : (a + b) % W k = a % W k + b := by
  have p : IsPrincipal (· + ·) (W.{u} k) := by
    have := isPrincipal_add_omega0_opow (k : Ordinal.{u})
    rwa [opow_natCast] at this
  conv_lhs => rw [← div_add_mod a (W k), add_assoc]
  rw [mul_add_mod_self, mod_eq_of_lt (p (mod_lt _ (W_ne k)) h)]

theorem E_add (h : E k a b) (h' : E k a' b') : E k (a + a') (b + b') := by
  by_cases l : a' < W k
  · obtain rfl := h'.eq_of_lt l
    refine ⟨by rw [mod_add_lt l, mod_add_lt l, h.1], ?_⟩
    have p : IsPrincipal (· + ·) (W.{u} k) := by
      have := isPrincipal_add_omega0_opow (k : Ordinal.{u})
      rwa [opow_natCast] at this
    exact ⟨fun m => p (h.2.mp (le_self_add.trans_lt m)) l, fun m => p (h.2.mpr (le_self_add.trans_lt m)) l⟩
  · have l' : W k ≤ b' := not_lt.mp fun m => l (h'.2.mpr m)
    have l := not_lt.mp l
    refine ⟨by rw [mod_add l, mod_add l', h'.1], ?_⟩
    exact iff_of_false (not_lt.mpr (l.trans le_add_self)) (not_lt.mpr (l'.trans le_add_self))

/-- What is left of a multiple of ω^k above a smaller ordinal is a nonzero multiple of ω^k. -/
theorem rest (h : a < c) (d : W k ∣ c) : W k ∣ c - a ∧ W k ≤ c - a := by
  have e : a + (c - a) = c := Ordinal.add_sub_cancel_of_le h.le
  have pos : c - a ≠ 0 := fun z => by rw [z, add_zero] at e; exact h.ne e
  have big : W k ≤ c - a := by
    by_contra l
    have m := mod_add_lt (a := a) (not_le.mp l)
    rw [e, mod_eq_zero_of_dvd d] at m
    exact pos (le_antisymm (m ▸ le_add_self) zero_le)
  refine ⟨dvd_of_mod_eq_zero ?_, big⟩
  rw [← mod_add (a := a) big, e, mod_eq_zero_of_dvd d]

theorem E_mult (h : W k ∣ a) (h' : W k ∣ b) (l : W k ≤ a) (l' : W k ≤ b) : E k a b :=
  ⟨by rw [mod_eq_zero_of_dvd h, mod_eq_zero_of_dvd h'], iff_of_false (not_lt.mpr l) (not_lt.mpr l')⟩

/-- **Splitting.** -/
theorem E_split {a₁ a₂ : Ordinal.{u}} (h : E (k+1) (a₁ + a₂) b) :
    ∃ b₁ b₂, b = b₁ + b₂ ∧ E k a₁ b₁ ∧ E k a₂ b₂ := by
  by_cases l : a₁ + a₂ < W (k+1)
  · exact ⟨a₁, a₂, (h.eq_of_lt l).symm, .refl _ _, .refl _ _⟩
  have lb : W (k+1) ≤ b := not_lt.mp fun m => l (h.2.mpr m)
  have la := not_lt.mp l
  by_cases s : a₂ < W (k+1)
  · -- the second part is a part of the remainder
    have m := mod_add_lt (a := a₁) s
    have l₁ : ¬ a₁ < W (k+1) := fun m => by
      have p : IsPrincipal (· + ·) (W.{u} (k+1)) := by
        have := isPrincipal_add_omega0_opow ((k+1 : ℕ) : Ordinal.{u})
        rwa [opow_natCast] at this
      exact l (p m s)
    refine ⟨W (k+1) * (b / W (k+1)) + a₁ % W (k+1), a₂, ?_, .mono (Nat.le_succ k) ⟨?_, ?_⟩, .refl _ _⟩
    · rw [add_assoc, ← m, h.1, div_add_mod]
    · rw [mul_add_mod_self, mod_mod]
    · refine iff_of_false l₁ (not_lt.mpr ?_)
      have : (1 : Ordinal.{u}) ≤ b / W (k+1) := (mul_le_iff_le_div (W_ne _)).mp (by rwa [mul_one])
      calc W (k+1) = W (k+1) * 1 := (mul_one _).symm
        _ ≤ W (k+1) * (b / W (k+1)) := mul_le_mul_right this _
        _ ≤ _ := le_self_add
  · -- the first part is absorbed
    have s := not_lt.mp s
    have e₂ : E k a₂ b := .mono (Nat.le_succ k)
      ⟨by rw [← h.1, mod_add s], iff_of_false (not_lt.mpr s) (not_lt.mpr lb)⟩
    have small : W k + a₁ % W k < W (k+1) := by
      calc W k + a₁ % W k < W k + W k := (add_lt_add_iff_left _).mpr (mod_lt _ (W_ne k))
        _ = W k * 2 := by rw [← one_add_one_eq_two, mul_add, mul_one]
        _ < W k * ω := mul_lt_mul_of_pos_left (natCast_lt_omega0 2) (W_pos k)
        _ = _ := (W_succ k).symm
    by_cases l₁ : a₁ < W k
    · exact ⟨a₁, b, (absorb (l₁.trans_le (W_le (Nat.le_succ k))) lb).symm, .refl _ _, e₂⟩
    · refine ⟨W k + a₁ % W k, b, (absorb small lb).symm, ⟨?_, iff_of_false l₁ (not_lt.mpr le_self_add)⟩, e₂⟩
      have := mul_add_mod_self (W.{u} k) 1 (a₁ % W k)
      rw [mul_one, mod_mod] at this
      exact this.symm

theorem sub_split (h : a ≤ b) (h' : b ≤ c) : c - a = (b - a) + (c - b) := by
  apply Ordinal.sub_eq_of_add_eq
  rw [← add_assoc, Ordinal.add_sub_cancel_of_le h, Ordinal.add_sub_cancel_of_le h']

/-- All differences of two families agree up to ω^k. -/
def Sim (k : ℕ) {ι : Type v} (t t' : ι → Ordinal.{u}) : Prop := ∀ i j, E k (t j - t i) (t' j - t' i)

theorem Sim.symm {ι : Type v} {t t' : ι → Ordinal.{u}} (h : Sim k t t') : Sim k t' t :=
  fun i j => (h i j).symm

theorem Sim.le {ι : Type v} {t t' : ι → Ordinal.{u}} (h : Sim k t t') (i j : ι) :
    t i ≤ t j ↔ t' i ≤ t' j := by
  rw [← Ordinal.sub_eq_zero_iff_le, ← Ordinal.sub_eq_zero_iff_le]
  exact (h j i).zero

/-- **Extension by one point.** The families contain 0 at the same place; κ is closed under addition. -/
theorem extend {ι : Type v} [Finite ι] {t t' : ι → Ordinal.{u}} (h : Sim (k+1) t t') {κ x : Ordinal.{u}}
    (hκ : IsPrincipal (· + ·) κ) (hx : x < κ) (ht : ∀ i, t' i < κ) (z : ι) (h0 : t z = 0) :
    ∃ x' < κ, ∀ i, E k (x - t i) (x' - t' i) ∧ E k (t i - x) (t' i - x') := by
  classical
  have := Fintype.ofFinite ι
  -- the last point up to x
  obtain ⟨p, hp, pm⟩ := Finset.exists_max_image (Finset.univ.filter fun i => t i ≤ x) t
    ⟨z, by simp [h0]⟩
  have px : t p ≤ x := (Finset.mem_filter.mp hp).2
  have pm (i) (l : t i ≤ x) : t i ≤ t p := pm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l⟩)
  -- a partner x' = t' p + d whose distance to p is right settles the points up to x
  have low {d : Ordinal.{u}} (hd : E k (x - t p) d) (i) (l : t i ≤ x) :
      E k (x - t i) (t' p + d - t' i) ∧ E k (t i - x) (t' i - (t' p + d)) := by
    have l' := (h.le i p).mp (pm i l)
    constructor
    · rw [sub_split (pm i l) px, sub_split l' le_self_add, Ordinal.add_sub_cancel]
      exact E_add ((h i p).mono (Nat.le_succ k)) hd
    · rw [Ordinal.sub_eq_zero_iff_le.mpr l, Ordinal.sub_eq_zero_iff_le.mpr (l'.trans le_self_add)]
      exact .refl _ _
  by_cases ex : ∃ i, x < t i
  · obtain ⟨q, hq, qm⟩ := Finset.exists_min_image (Finset.univ.filter fun i => x < t i) t
      (by obtain ⟨i, hi⟩ := ex; exact ⟨i, by simpa using hi⟩)
    have xq : x < t q := (Finset.mem_filter.mp hq).2
    have qm (i) (l : x < t i) : t q ≤ t i := qm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l⟩)
    have g := h p q
    rw [sub_split px xq.le] at g
    obtain ⟨d, d', e, hd, hd'⟩ := E_split g
    have pq : t' p ≤ t' q := (h.le p q).mp (px.trans xq.le)
    have e' : t' p + d + d' = t' q := by rw [add_assoc, ← e, Ordinal.add_sub_cancel_of_le pq]
    have le : t' p + d ≤ t' q := e' ▸ le_self_add
    refine ⟨t' p + d, le.trans_lt (ht q), fun i => ?_⟩
    rcases le_or_gt (t i) x with l | l
    · exact low hd i l
    · have qi := (h.le q i).mp (qm i l)
      constructor
      · rw [Ordinal.sub_eq_zero_iff_le.mpr l.le, Ordinal.sub_eq_zero_iff_le.mpr (le.trans qi)]
        exact .refl _ _
      · rw [sub_split xq.le (qm i l), sub_split le qi]
        refine E_add ?_ ((h q i).mono (Nat.le_succ k))
        rwa [← e', Ordinal.add_sub_cancel]
  · simp only [not_exists, not_lt] at ex
    exact ⟨t' p + (x - t p), hκ (ht p) ((Ordinal.sub_le_self _ _).trans_lt hx),
      fun i => low (.refl _ _) i (ex i)⟩

/-- Two points beyond the families that are multiples of ω^k are partners. -/
theorem generic {ι : Type v} {t t' : ι → Ordinal.{u}} {x x' : Ordinal.{u}} (hx : W k ∣ x) (hx' : W k ∣ x')
    (l : ∀ i, t i < x) (l' : ∀ i, t' i < x') (i : ι) :
    E k (x - t i) (x' - t' i) ∧ E k (t i - x) (t' i - x') := by
  refine ⟨E_mult (rest (l i) hx).1 (rest (l' i) hx').1 (rest (l i) hx).2 (rest (l' i) hx').2, ?_⟩
  rw [Ordinal.sub_eq_zero_iff_le.mpr (l i).le, Ordinal.sub_eq_zero_iff_le.mpr (l' i).le]
  exact .refl _ _

end LogicUnity.CrossRepo.MainCoitPart
