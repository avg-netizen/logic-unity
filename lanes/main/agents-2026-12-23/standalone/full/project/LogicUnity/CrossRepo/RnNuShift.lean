-- Origin: logic-unity, module LogicUnity.CrossRepo.RnNuShift; 37 of 354 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import LogicUnity.CrossRepo.RnAllRowCore313
import LogicUnity.CrossRepo.RnLimitIterationCode
import LogicUnity.CrossRepo.RnSerialCalibration
import LogicUnity.CrossRepo.RnSharedExactShift

/-! # RnNuShift

3 of the 32 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnNu:
`Clean`, `shift`, `two_between`.
-/

namespace LogicUnity.CrossRepo.RnNu

open Ordinal OriginalProblems.Patterns

open LogicUnity.CrossRepo.RnSerialCalibration

open LogicUnity.CrossRepo.RnTopPointUnconditional

open LogicUnity.CrossRepo.RnSharedExact (ConstAbove iso_of_zeroC)

open LogicUnity.CrossRepo.RnLimitIterationCode (iterationSup value_lt_iterationSup)

open scoped Ordinal

variable {rows : Rows}

local notation "S" => iterationSup

local notation "C" => iterationSup * ω

local notation "T" => iterationSup * ω + iterationSup

local notation "B" => RnLimitRowCode.value

/-- All atoms from the fixed part are constant on the open interval. -/
def Clean (rows : Rows) (x y : Ord) : Prop :=
  ∀ u ≤ x, ∀ z, x < z → z < y → (rows 1 u z ↔ rows 1 u x) ∧ ¬ rows 2 u z

theorem shift (hR : presents (· ≤ 2) false rows) {x y a b : Ord} (h : Clean rows x y)
    (ha : 0 < a) (hab : a ≤ b) (hb : x + b ≤ y) :
    (rows 1 (x+a) (x+b) ↔ rows 1 a b) ∧ (rows 2 (x+a) (x+b) ↔ rows 2 a b) := by
  have a1 := Order.one_le_iff_pos.2 ha
  have b1 := a1.trans hab
  have e := Ordinal.add_sub_cancel_of_le b1
  have hC : ConstAbove rows (x+1) (b-1) := by
    intro u hu p q hp hp' hq hq'
    rw [add_assoc, e] at hp' hq'
    have hp0 := h u (Order.lt_add_one_iff.1 hu) p (Order.add_one_le_iff.1 hp) (hp'.trans_le hb)
    have hq0 := h u (Order.lt_add_one_iff.1 hu) q (Order.add_one_le_iff.1 hq) (hq'.trans_le hb)
    exact ⟨hp0.1.trans hq0.1.symm, iff_of_false hp0.2 hq0.2⟩
  have hO : OpenWall rows 1 := by
    intro u hu z hz
    exact hardWall_zero hR u (Order.lt_one_iff.1 hu).le z (zero_lt_one.trans_le hz)
  have hI : IsoBelow rows (x+1) 1 (b-1+1) := by
    apply iso_of_zeroC hR hC (RnSharedExact.OpenWall.constAbove hR hO _)
    intro c _ _
    rcases eq_zero_or_pos c with rfl | hc
    · simp only [add_zero]
      exact ⟨iff_of_true (rows_refl hR one_pos (by decide) _) (rows_refl hR one_pos (by decide) _),
        iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)⟩
    · have n1 := not_rows1_succ hR (lt_add_pos (x+1) hc)
      have n2 : ¬ rows 1 1 (1+c) := by
        simpa using not_rows1_succ hR (lt_add_pos ((0 : Ord)+1) hc)
      exact ⟨iff_of_false n1 n2, iff_of_false (fun r => n1 (rows2_rows1 hR r))
        (fun r => n2 (rows2_rows1 hR r))⟩
  have ea := Ordinal.add_sub_cancel_of_le a1
  have hh := hI (a-1) (b-1) (by rw [← add_le_add_iff_left (1:Ord), ea,e]; exact hab)
    (lt_add_one _)
  rwa [add_assoc, add_assoc, ea,e] at hh

theorem two_between (hR : presents (· ≤ 2) false rows) {u x y : Ord}
    (hu : u ≤ x) (hx : x ≤ y) (h1 : rows 1 x y) (h2 : rows 2 u y) : rows 2 u x :=
  RnAllRowCore313.rowTwo_between_of_rowOne hR (by decide) le_rfl h2 h1 hu hx

end LogicUnity.CrossRepo.RnNu
