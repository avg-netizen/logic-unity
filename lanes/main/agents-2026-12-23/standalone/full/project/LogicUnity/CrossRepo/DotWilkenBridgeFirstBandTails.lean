-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenBridgeFirstBandTails; 28 of 122 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotAnswerCoreWallRelative
import LogicUnity.CrossRepo.RnSigmaExactUnconditional

/-! # DotWilkenBridgeFirstBandTails

2 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstBandTails:
`opow_dvd_opow_of_le`, `cofinal_opow_dvd`.
-/

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstBandTails

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O)

open RnSigmaExactUnconditional (omega_mul_lim)

theorem opow_dvd_opow_of_le {i j : O} (le : i≤j) : (ω:O)^i∣(ω:O)^j := by
  refine ⟨ω^(j-i),?_⟩
  rw [←opow_add,Ordinal.add_sub_cancel_of_le le]

/-- Extend the finite exponent divisibility step in RnSigmaExactUnconditional
to every ordinal exponent. -/
theorem cofinal_opow_dvd {η j : O} (p : 0<η) (D : (ω:O)^(j+1)∣η) :
    ∀ δ<η, ∃ γ, δ<γ ∧ γ<η ∧ (ω:O)^j∣γ := by
  obtain ⟨q,Q⟩ := D
  have q0 : 0<q := by
    by_contra! le
    rw [nonpos_iff_eq_zero.1 le,mul_zero] at Q
    exact p.ne' Q
  let w : O := (ω:O)^j
  have wp : 0<w := opow_pos _ omega0_pos
  have Eq : η=w*(ω*q) := by
    rw [Q,opow_add_one,mul_assoc]
  intro δ dη
  have low : δ/w<ω*q := by
    by_contra! hi
    exact dη.not_ge (calc η=w*(ω*q) := Eq
                        _≤w*(δ/w) := mul_le_mul_right hi w
                        _≤δ := Ordinal.mul_div_le δ w)
  refine ⟨w*(δ/w+1),?_,?_,dvd_mul_right _ _⟩
  · rw [mul_add_one]
    conv_lhs => rw [←Ordinal.div_add_mod δ w]
    exact (add_lt_add_iff_left _).2 (Ordinal.mod_lt _ wp.ne')
  · rw [Eq]
    exact (Ordinal.isNormal_mul_right wp).strictMono (omega_mul_lim q0 _ low)

end LogicUnity.CrossRepo.DotWilkenBridgeFirstBandTails
