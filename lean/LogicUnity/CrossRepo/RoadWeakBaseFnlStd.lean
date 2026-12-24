import LogicUnity.CrossRepo.RoadWeakBaseFnlSen

/-!
# WEAK BASE: the finite form with k + i rows for the tapes of the library, and an example

* **`flm_tapes`**: for every k there is n such that among any n recognized tapes, the i-th with at most k + i rows, an earlier one is covered by a later one. Usual numbers, `Recognized` and `Covers` of the library; no codes.
* `smallT`, `bigT`: the tapes of the terms s and move s s () () (s the seed), with 8 and 24 rows. **`ex_cov`**: the first is covered by the second and not conversely. `ex_two`: so for k = 24 the number n = 2 is not enough.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnl
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Std LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadFiniteProof.Reduce LogicUnity.TrackA.Raw

set_option autoImplicit false

theorem ls_tape (U : Pat) : Ls (ct U) := by
  induction U with
  | nil => exact ls_nil
  | cons r U h => exact ls_cons.mpr h
theorem rcg_tape (U : Pat) : Rcg (ct U) ↔ Recognized U := by
  rw [Rcg, prs_std, Ne, oc_zero, Recognized, Option.isSome_iff_ne_none]
/-- **The finite form with k + i rows, for the tapes of the library.** -/
theorem flm_tapes (k : ℕ) : ∃ n : ℕ, ∀ f : ℕ → Pat, (∀ i, i < n → Recognized (f i) ∧ (f i).length ≤ k + i) → ∃ i j, i < j ∧ j < n ∧ Covers (f i) (f j) := by
  obtain ⟨n, h⟩ := ffmB_nat fun i => k + i
  refine ⟨n, fun f hf => ?_⟩
  obtain ⟨i, j, a, b, c⟩ := h (fun i => ct (f i)) fun i hi => ⟨ls_tape _, (rcg_tape _).mpr (hf i hi).1, by rw [ct_len, nn_le]; exact (hf i hi).2⟩
  exact ⟨i, j, a, b, (cov_std _ _).mp c⟩

/-- The tape of the seed s: 8 rows. -/
def smallT : Pat := emitTape (epsStep 5) .seed
/-- The tape of move s s () (): 24 rows. -/
def bigT : Pat := emitTape (epsStep 5) (.move .seed .seed 0 (fun i => i.elim0) [])
theorem ex_rows : smallT.length = 8 ∧ bigT.length = 24 ∧ smallT <+: bigT := by decide +kernel
theorem ex_rec : Recognized smallT ∧ Recognized bigT := by decide +kernel
/-- **The smaller tape is covered by the larger one, not conversely.** -/
theorem ex_cov : Covers smallT bigT ∧ ¬ Covers bigT smallT := by decide +kernel
/-- For k = 24 the number n = 2 is not enough: take the larger tape first. -/
theorem ex_two : ∃ f : ℕ → Pat, (∀ i, i < 2 → Recognized (f i) ∧ (f i).length ≤ 24 + i) ∧ ¬ ∃ i j, i < j ∧ j < 2 ∧ Covers (f i) (f j) := by
  refine ⟨fun i => if i = 0 then bigT else smallT, fun i hi => ?_, ?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨ex_rec.2, ex_rows.2.1.le⟩
    · exact ⟨ex_rec.1, ex_rows.1.le.trans (by norm_num)⟩
  · rintro ⟨i, j, a, b, c⟩
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact ex_cov.2 c
end LogicUnity.CrossRepo.WeakBase.Fnl
