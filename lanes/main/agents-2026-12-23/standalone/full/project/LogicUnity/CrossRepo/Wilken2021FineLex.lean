-- Origin: logic-unity, module LogicUnity.CrossRepo.Wilken2021FineLex; 43 of 413 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (note A-R1112, which presents the file).
import LogicUnity.CrossRepo.Wilken2021FineLoc

/-! # Wilken2021FineLex

5 of the 22 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Wilken2021:
`add_mod_opow_succ`, `principal_eq_opow`, `IsLastSplit.unique`.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

variable {Ω : ℕ → Ordinal.{0}}

/-- `(a + b) mod ω^(e+1) = (a mod ω^(e+1)) + b` for `b < ω^(e+1)`. -/
theorem add_mod_opow_succ {e a b : Ordinal.{0}} (hb : b < ω ^ (e + 1)) :
    (a + b) % ω ^ (e + 1) = a % ω ^ (e + 1) + b := by
  have hD : ω ^ (e + 1) ≠ 0 := opow_ne_zero _ omega0_ne_zero
  have hr : a % ω ^ (e + 1) < ω ^ (e + 1) := mod_lt _ hD
  conv_lhs => rw [← div_add_mod a (ω ^ (e + 1)), add_assoc]
  rw [mul_add_mod_self, mod_eq_of_lt (isPrincipal_add_omega0_opow _ hr hb)]

theorem principal_eq_opow {p : Ordinal.{0}} (hP : IsPrincipal (· + ·) p) (h0 : p ≠ 0) :
    ∃ e : Ordinal.{0}, ω ^ e = p := by
  obtain ⟨f, hf⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 hP).resolve_left h0
  exact ⟨f, hf⟩

theorem dvd_add' {p a b : Ordinal.{0}} (ha : p ∣ a) (hb : p ∣ b) : p ∣ a + b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨u + v, (mul_add _ _ _).symm⟩

/-- Two NF splits of the same ordinal cannot have ends `ω^e`, `ω^f` with `e < f`. -/
theorem IsLastSplit.not_lt_end {a b x e f : Ordinal.{0}} (ha : IsLastSplit a (ω ^ e) x)
    (hb : IsLastSplit b (ω ^ f) x) : ¬ e < f := by
  intro hef
  have h1 : ω ^ (e + 1) ∣ ω ^ f := opow_dvd_opow ω (Order.add_one_le_of_lt hef)
  have hdvd : ω ^ (e + 1) ∣ x := by
    rw [hb.1]; exact dvd_add' (h1.trans hb.2.2.2) h1
  have hlt : ω ^ e < ω ^ (e + 1) :=
    (opow_lt_opow_iff_right one_lt_omega0).2 (Order.lt_add_one_iff.2 le_rfl)
  have hm := add_mod_opow_succ (a := a) hlt
  rw [← ha.1, dvd_iff_mod_eq_zero.1 hdvd] at hm
  exact opow_ne_zero e omega0_ne_zero (le_antisymm (le_add_self.trans_eq hm.symm) zero_le)

/-- The split `η =NF η' + η₀` is unique. -/
theorem IsLastSplit.unique {a p b q x : Ordinal.{0}} (ha : IsLastSplit a p x)
    (hb : IsLastSplit b q x) : a = b ∧ p = q := by
  obtain ⟨e, rfl⟩ := principal_eq_opow ha.2.1 ha.2.2.1
  obtain ⟨f, rfl⟩ := principal_eq_opow hb.2.1 hb.2.2.1
  have hef : e = f := le_antisymm (not_lt.1 (hb.not_lt_end ha)) (not_lt.1 (ha.not_lt_end hb))
  subst hef
  refine ⟨?_, rfl⟩
  have hx : a + ω ^ e = b + ω ^ e := ha.1.symm.trans hb.1
  have hpos : (0 : Ordinal.{0}) < ω ^ e := opow_pos e omega0_pos
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hx ((dvd_add_le ha.2.2.2 hb.2.2.2 h).trans_lt
      (lt_add_of_pos_right b hpos)).ne
  · exact h
  · exact absurd hx.symm ((dvd_add_le hb.2.2.2 ha.2.2.2 h).trans_lt
      (lt_add_of_pos_right a hpos)).ne

end LogicUnity.CrossRepo.Wilken2021
