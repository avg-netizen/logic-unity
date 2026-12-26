-- Origin: logic-lineages, module Proofs.Dec8.IV6BandTerms; 53 of 258 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Nat.Count
import Mathlib.ModelTheory.Order
import Mathlib.Order.WellQuasiOrder
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FinCases
import OriginalProblems.Patterns

/-! # IV6BandTerms

5 of the 18 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8:
`omega_term_ge_head`, `omega_term_lt_next_head`, `compare_omega_terms`, `eq_omega_terms`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Classical

open scoped Ordinal

theorem omega_term_ge_head (u : Ord) {n : ℕ} (hn : 0<n) (r : Ord) :
    (ω : Ord)^u≤ω^u * n+r := by
  have hN : (1 : Ord)≤(n : Ord) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn.ne')
  exact (by simpa only [mul_one] using
    (Ordinal.isNormal_mul_right (opow_pos u omega0_pos)).monotone hN :
      (ω : Ord)^u≤ω^u * n).trans le_self_add

theorem omega_term_lt_next_head (u : Ord) (n : ℕ) {r : Ord} (hr : r<(ω : Ord)^u) :
    (ω : Ord)^u*n+r<ω^(Order.succ u) := by
  calc
    (ω : Ord)^u*n+r < ω^u*n+ω^u := (Ordinal.isNormal_add_right _).strictMono hr
    _ = ω^u*((n : Ord)+1) := by rw [mul_add,mul_one]
    _ < ω^u*ω := (Ordinal.isNormal_mul_right (opow_pos u omega0_pos)).strictMono
      (by simpa only [Nat.cast_succ] using Ordinal.natCast_lt_omega0 (n+1))
    _ = ω^(Order.succ u) := (opow_succ _ _).symm

theorem omega_term_lt_coeff {u r : Ord} {m n : ℕ} (h : m<n) (hr : r<(ω : Ord)^u) :
    (ω : Ord)^u*m+r<ω^u*n := by
  calc
    (ω : Ord)^u*m+r < ω^u*m+ω^u := (Ordinal.isNormal_add_right _).strictMono hr
    _ = ω^u*((m+1 : ℕ) : Ord) := by rw [Nat.cast_succ,mul_add,mul_one]
    _ ≤ ω^u*n := (Ordinal.isNormal_mul_right (opow_pos u omega0_pos)).monotone
      (by exact_mod_cast (Nat.succ_le_of_lt h))

theorem compare_omega_terms {u v r s : Ord} {m n : ℕ}
    (hm : 0<m) (hn : 0<n) (hr : r<(ω : Ord)^u) (hs : s<(ω : Ord)^v) :
    (ω : Ord)^u*m+r<ω^v*n+s ↔ u<v ∨ (u=v ∧ (m<n ∨ (m=n ∧ r<s))) := by
  have auxHead {w z q t : Ord} {i j : ℕ}
      (h : w<z) (hi : q<(ω : Ord)^w) (hj : 0<j) :
      (ω : Ord)^w*i+q<ω^z*j+t :=
    (omega_term_lt_next_head w i hi).trans_le
      (((Ordinal.isNormal_opow one_lt_omega0).monotone (Order.succ_le_of_lt h)).trans
        (omega_term_ge_head z hj t))
  rcases lt_trichotomy u v with h|rfl|h
  · exact iff_of_true (auxHead h hr hn) (Or.inl h)
  · rcases lt_trichotomy m n with h|rfl|h
    · exact iff_of_true ((omega_term_lt_coeff h hr).trans_le le_self_add)
        (Or.inr ⟨rfl,Or.inl h⟩)
    · simp only [lt_irrefl, false_or, true_and]
      exact (Ordinal.isNormal_add_right _).strictMono.lt_iff_lt
    · exact iff_of_false ((omega_term_lt_coeff h hs).trans_le le_self_add).not_gt
        (by simp [h.not_gt,h.ne'])
  · exact iff_of_false (auxHead h hs hm).not_gt (by simp [h.not_gt,h.ne'])

theorem eq_omega_terms {u v r s : Ord} {m n : ℕ}
    (hm : 0<m) (hn : 0<n) (hr : r<(ω : Ord)^u) (hs : s<(ω : Ord)^v) :
    (ω : Ord)^u*m+r=ω^v*n+s ↔ u=v ∧ m=n ∧ r=s := by
  refine ⟨fun h => ?_,fun ⟨rfl,rfl,rfl⟩ => rfl⟩
  have hL := mt (compare_omega_terms hn hm hs hr).mpr (lt_irrefl _ ∘ (h ▸ ·))
  have hR := mt (compare_omega_terms hm hn hr hs).mpr (lt_irrefl _ ∘ (h.symm ▸ ·))
  have he : u=v := le_antisymm (le_of_not_gt (fun hh => hL (Or.inl hh)))
    (le_of_not_gt (fun hh => hR (Or.inl hh)))
  subst v
  have he : m=n := le_antisymm (le_of_not_gt (fun hh => hL (Or.inr ⟨rfl,Or.inl hh⟩)))
    (le_of_not_gt (fun hh => hR (Or.inr ⟨rfl,Or.inl hh⟩)))
  subst n
  exact ⟨rfl,rfl,(Ordinal.isNormal_add_right _).strictMono.injective h⟩

end Proofs.Dec8
