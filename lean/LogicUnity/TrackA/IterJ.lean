import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Tactic

/-!
# LogicUnity.TrackA.IterJ

The iteration hierarchy `J` of notes A-R09 §2: `J 0 a = a + ω ^ a` (one graft),
`J (l + 1) a` is the supremum of the finite iterates of `J l` at `a`, and `J l a` is the
supremum of `J μ a`, `μ < l`, at limits.  (So `J l` is `g = J 0` iterated `ω ^ l` times.)

The facts used by Theorem J: `J` is strictly inflationary in `a`, strictly increasing and
continuous in `l`, and the supremum defining `J (l + 1)` may be taken along `2 ^ (m + 1)`.
-/

namespace LogicUnity.TrackA

open Ordinal Order

/-- The iteration hierarchy. -/
noncomputable def J (l : Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} :=
  Ordinal.limitRecOn l (fun a => a + ω ^ a)
    (fun _ Jl a => ⨆ n : ℕ, Jl^[n] a)
    (fun l _ IH a => ⨆ μ : Set.Iio l, IH μ.1 μ.2 a)

theorem J_zero (a : Ordinal.{0}) : J 0 a = a + ω ^ a := by
  unfold J; rw [limitRecOn_zero]

theorem J_add_one (l a : Ordinal.{0}) : J (l + 1) a = ⨆ n : ℕ, (J l)^[n] a := by
  unfold J; rw [limitRecOn_add_one]

theorem J_limit {l : Ordinal.{0}} (h : IsSuccLimit l) (a : Ordinal.{0}) :
    J l a = ⨆ μ : Set.Iio l, J μ.1 a := by
  unfold J; rw [limitRecOn_limit _ _ _ _ h]

/-- `J l` is strictly inflationary. -/
theorem lt_J (l : Ordinal.{0}) : ∀ a : Ordinal.{0}, a < J l a := by
  induction l using Ordinal.limitRecOn with
  | zero =>
    intro a
    rw [J_zero]
    exact lt_add_of_pos_right a (opow_pos a omega0_pos)
  | add_one l ih =>
    intro a
    rw [J_add_one]
    exact lt_of_lt_of_le (ih a) (Ordinal.le_iSup (fun n : ℕ => (J l)^[n] a) 1)
  | limit l hl _ =>
    intro a
    rw [J_limit hl]
    have h0 : (0 : Ordinal.{0}) < l := pos_iff_ne_zero.2 hl.ne_bot
    have := Ordinal.le_iSup (fun μ : Set.Iio l => J μ.1 a) ⟨0, h0⟩
    refine lt_of_lt_of_le ?_ this
    show a < J 0 a
    rw [J_zero]
    exact lt_add_of_pos_right a (opow_pos a omega0_pos)

theorem J_iter_mono (l a : Ordinal.{0}) : Monotone fun n : ℕ => (J l)^[n] a :=
  monotone_nat_of_le_succ fun n => by
    show (J l)^[n] a ≤ (J l)^[n + 1] a
    rw [Function.iterate_succ_apply']
    exact (lt_J l _).le

theorem J_iter_lt (l a : Ordinal.{0}) (n : ℕ) : (J l)^[n] a < J (l + 1) a := by
  rw [J_add_one]
  have h1 : (J l)^[n] a < (J l)^[n + 1] a := by
    rw [Function.iterate_succ_apply']; exact lt_J l _
  exact lt_of_lt_of_le h1 (Ordinal.le_iSup (fun n : ℕ => (J l)^[n] a) (n + 1))

/-- The supremum defining `J (l + 1)` along the subsequence `2 ^ (m + 1)`. -/
theorem J_add_one_pow (l a : Ordinal.{0}) : ⨆ m : ℕ, (J l)^[2 ^ (m + 1)] a = J (l + 1) a := by
  rw [J_add_one]
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun n : ℕ => (J l)^[n] a) (2 ^ (m + 1))
  · apply Ordinal.iSup_le
    intro n
    have hn : n ≤ 2 ^ (n + 1) :=
      (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
    exact (J_iter_mono l a hn).trans (Ordinal.le_iSup (fun m : ℕ => (J l)^[2 ^ (m + 1)] a) n)

theorem J_le_add_one (l a : Ordinal.{0}) : J l a ≤ J (l + 1) a := by
  have := (J_iter_lt l a 1).le
  simpa using this

/-- `J` is monotone in its index. -/
theorem J_mono (a : Ordinal.{0}) : ∀ {μ l : Ordinal.{0}}, μ ≤ l → J μ a ≤ J l a := by
  intro μ l
  induction l using Ordinal.limitRecOn with
  | zero =>
    intro h
    rw [nonpos_iff_eq_zero.1 h]
  | add_one l ih =>
    intro h
    rcases h.lt_or_eq with h | h
    · exact (ih (Order.lt_add_one_iff.1 h)).trans (J_le_add_one l a)
    · rw [h]
  | limit l hl _ =>
    intro h
    rcases h.lt_or_eq with h | h
    · rw [J_limit hl]
      exact Ordinal.le_iSup (fun ν : Set.Iio l => J ν.1 a) ⟨μ, h⟩
    · rw [h]

/-- `J` is strictly increasing in its index. -/
theorem J_strict (a : Ordinal.{0}) {μ l : Ordinal.{0}} (h : μ < l) : J μ a < J l a := by
  have h1 : J μ a < J (μ + 1) a := by
    have := J_iter_lt μ a 1
    simpa using this
  exact lt_of_lt_of_le h1 (J_mono a (Order.add_one_le_of_lt h))

/-- Continuity in the index along a sequence from below. -/
theorem J_iSup (a : Ordinal.{0}) {l : Ordinal.{0}} (f : ℕ → Ordinal.{0}) (hf : ∀ m, f m < l)
    (hsup : ⨆ m, f m = l) : ⨆ m, J (f m) a = J l a := by
  have hlim : IsSuccLimit l := by
    rcases zero_or_succ_or_isSuccLimit l with h | ⟨b, hb⟩ | h
    · exact absurd (hf 0) (by rw [h]; exact not_lt.2 zero_le)
    · exfalso
      have hle : ⨆ m, f m ≤ b := Ordinal.iSup_le fun m => by
        have := hf m
        rw [← hb] at this
        exact Order.lt_succ_iff.1 this
      rw [hsup, ← hb] at hle
      exact absurd hle (not_le.2 (Order.lt_succ b))
    · exact h
  rw [J_limit hlim]
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun ν : Set.Iio l => J ν.1 a) ⟨f m, hf m⟩
  · apply Ordinal.iSup_le
    intro ν
    have hν : ν.1 < ⨆ m, f m := by rw [hsup]; exact ν.2
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hν
    exact (J_mono a hm.le).trans (Ordinal.le_iSup (fun m => J (f m) a) m)

end LogicUnity.TrackA
