-- Origin: logic-unity, module LogicUnity.CrossRepo.RnIndexCalibrationCore; 47 of 245 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import LogicUnity.CrossRepo.RnCanonicalValueLimit
import LogicUnity.CrossRepo.RnII3Canonical313
import LogicUnity.CrossRepo.RnUnmarkedCore313

/-! # RnIndexCalibrationCore

7 of the 17 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnIndexCalibration:
`S`, `mem_iff`, `hardWall_of_mem`, `zero_mem`, `valueIndex_le_of`, `valueIndex_le_val`,
`valueIndex_ge_of_strictMono`.
-/

namespace LogicUnity.CrossRepo.RnIndexCalibration

open OriginalProblems.Patterns Ordinal Proofs.N61

open LogicUnity.CrossRepo.RnCanonicalValueLimit

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall shift_row hardWall_add hardWall_zero)

/-- The complete original order-two image. -/
abbrev S : Set Ord := canonicalRange 2

theorem mem_iff {x : Ord} :
    x ∈ S ↔ x < Alexander313.Carlson.coreBound ∧ HardWall RnWilken313.rows x := by
  show x ∈ canonicalRange 2 ↔ _
  rw [← RnII3Canonical313.image_eq_canonicalRange]
  exact RnUnmarkedCore313.mem_unmarkedMaxima_iff_wilkenHardWall

theorem hardWall_of_mem {x : Ord} (hx : x ∈ S) : HardWall RnWilken313.rows x :=
  (mem_iff.1 hx).2

theorem zero_mem {a : Ord} (ha : a ∈ S) : (0 : Ord) ∈ S :=
  mem_iff.2 ⟨zero_le.trans_lt (mem_iff.1 ha).1, hardWall_zero RnWilken313.presents_rows⟩

/-- The position of `v` is at most any ordinal above the positions of all earlier values. -/
theorem valueIndex_le_of {n : ℕ} (v : canonicalRange n) (β : Ord)
    (h : ∀ w : canonicalRange n, w.val < v.val → valueIndex w < β) : valueIndex v ≤ β := by
  by_contra hlt
  push Not at hlt
  obtain ⟨w, hw⟩ := valueIndex_surjective_below (hlt.trans (valueIndex_lt_answer v))
  have hwv : valueIndex w < valueIndex v := by rw [hw]; exact hlt
  have := h w ((valueIndex_lt_iff w v).1 hwv)
  rw [hw] at this
  exact lt_irrefl _ this

/-- Positions never exceed values. -/
theorem valueIndex_le_val {n : ℕ} (v : canonicalRange n) : valueIndex v ≤ v.val := by
  suffices key : ∀ α : Ord, ∀ v : canonicalRange n, v.val = α → valueIndex v ≤ α from
    key _ v rfl
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro v hv
    apply valueIndex_le_of
    intro w hw
    exact (ih w.val (hv ▸ hw) w rfl).trans_lt (hv ▸ hw)

/-- A strictly monotone map from `Iio γ` into the values below `v` forces `γ ≤ ι v`. -/
theorem valueIndex_ge_of_strictMono {n : ℕ} (v : canonicalRange n) (γ : Ord)
    (f : Ord → canonicalRange n) (hf : ∀ α β, α < β → β < γ → f α < f β)
    (hv : ∀ α < γ, f α < v) : γ ≤ valueIndex v := by
  have hge : ∀ α < γ, α ≤ valueIndex (f α) := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro hα
      apply le_of_forall_lt
      intro β hβ
      exact (ih β hβ (hβ.trans hα)).trans_lt ((valueIndex_lt_iff _ _).2 (hf β α hβ hα))
  apply le_of_forall_lt
  intro α hα
  exact (hge α hα).trans_lt ((valueIndex_lt_iff _ _).2 (hv α hα))

end LogicUnity.CrossRepo.RnIndexCalibration
