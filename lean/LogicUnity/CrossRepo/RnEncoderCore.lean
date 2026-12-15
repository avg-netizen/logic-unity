import LogicUnity.CrossRepo.RnCanonicalValueLimit

/-!
# Order-type continuous encoders into the complete canonical image

Lane: I-1 / II-3, Candidate A unit-forest sources ↔ original pure order-two values.
Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-ENCODER-draft.md`.

The complete canonical image `canonicalRange n` is order isomorphic to
`Iio (canonicalAnswer n)` (`canonicalAnswer_iso`); `valueIndex` is the position.
This module proves the general, source-independent laws of encoders into it.

* `IsLeastAbove g v`: `v` is the least image value strictly above every `g m`
  (Gemini's order-type continuity, stated without a raw supremum).
* `isLeastAbove_iff_valueIndex`: for a sequence with no largest term, order-type
  continuity is exactly continuity of positions: `ι v = sup_m ι (g m)`.
* `isLeastAbove_iff_iSup` (order two): it is also exactly Gemini's formulation
  "least value strictly above `sup_m g m`", since no such supremum is a value
  (universal hard walls, A-R1043).
* `isLeast_gt_iff_valueIndex`: "next value" is `ι + 1`.
* `index_ge_rank` (**general lower bound**): if a source class is closed downward in
  rank, every rank-strictly-monotone encoder satisfies `rank ≤ ι ∘ H`.  Hence the
  position-faithful encoder `enumValue ∘ rank` is the pointwise least strictly
  monotone encoder (`enumValue_le_of_strictMono`), and a strictly monotone encoder
  exists iff every rank is below `canonicalAnswer n` (`rank_lt_answer_of_strictMono`).
-/

namespace LogicUnity.CrossRepo.RnEncoderCore

open OriginalProblems.Patterns Ordinal Proofs.N61
open LogicUnity.CrossRepo.RnCanonicalValueLimit

/-! ### 1. Positions -/

theorem idx_lt {n : ℕ} (a b : canonicalRange n) : valueIndex a < valueIndex b ↔ a < b :=
  valueIndex_lt_iff a b

theorem idx_le {n : ℕ} (a b : canonicalRange n) : valueIndex a ≤ valueIndex b ↔ a ≤ b :=
  valueIndex_le_iff a b

/-- The value at position `α` of the complete canonical image. -/
noncomputable def enumValue (n : ℕ) (α : Ord) (h : α < canonicalAnswer n) : canonicalRange n :=
  (canonicalAnswer_iso n).symm ⟨α, h⟩

theorem valueIndex_enumValue (n : ℕ) (α : Ord) (h : α < canonicalAnswer n) :
    valueIndex (enumValue n α h) = α := by
  simp [valueIndex, enumValue]

theorem enumValue_valueIndex {n : ℕ} (v : canonicalRange n) :
    enumValue n (valueIndex v) (valueIndex_lt_answer v) = v := by
  simp [valueIndex, enumValue]

theorem eq_iff_valueIndex_eq {n : ℕ} (a b : canonicalRange n) :
    a = b ↔ valueIndex a = valueIndex b := by
  constructor
  · rintro rfl; rfl
  · intro h
    exact le_antisymm ((idx_le a b).1 h.le) ((idx_le b a).1 h.ge)

theorem eq_enumValue_iff {n : ℕ} (v : canonicalRange n) (α : Ord) (h : α < canonicalAnswer n) :
    v = enumValue n α h ↔ valueIndex v = α := by
  rw [eq_iff_valueIndex_eq, valueIndex_enumValue]

theorem enumValue_lt_iff {n : ℕ} {α β : Ord} (hα : α < canonicalAnswer n)
    (hβ : β < canonicalAnswer n) : enumValue n α hα < enumValue n β hβ ↔ α < β := by
  rw [← idx_lt, valueIndex_enumValue, valueIndex_enumValue]

theorem enumValue_le_iff {n : ℕ} {α β : Ord} (hα : α < canonicalAnswer n)
    (hβ : β < canonicalAnswer n) : enumValue n α hα ≤ enumValue n β hβ ↔ α ≤ β := by
  rw [← idx_le, valueIndex_enumValue, valueIndex_enumValue]

/-! ### 2. Order-type continuity, successor and zero laws -/

/-- `v` is the least image value strictly above every term of `g`. -/
def IsLeastAbove {n : ℕ} (g : ℕ → canonicalRange n) (v : canonicalRange n) : Prop :=
  IsLeast {w : canonicalRange n | ∀ m, g m < w} v

/-- The sequence has no largest term. -/
def NoMax {n : ℕ} (g : ℕ → canonicalRange n) : Prop := ∀ m, ∃ m', g m < g m'

theorem valueIndex_lt_iSup {n : ℕ} {g : ℕ → canonicalRange n} (hg : NoMax g) (m : ℕ) :
    valueIndex (g m) < ⨆ k, valueIndex (g k) := by
  obtain ⟨m', hm'⟩ := hg m
  exact ((valueIndex_lt_iff _ _).2 hm').trans_le (Ordinal.le_iSup (fun k => valueIndex (g k)) m')

/-- **Order-type continuity = positional continuity.** -/
theorem isLeastAbove_iff_valueIndex {n : ℕ} {g : ℕ → canonicalRange n} (hg : NoMax g)
    (v : canonicalRange n) :
    IsLeastAbove g v ↔ valueIndex v = ⨆ m, valueIndex (g m) := by
  constructor
  · intro hv
    have hle : (⨆ m, valueIndex (g m)) ≤ valueIndex v :=
      Ordinal.iSup_le fun m => ((valueIndex_lt_iff _ _).2 (hv.1 m)).le
    refine le_antisymm ?_ hle
    by_contra hlt
    have hlt' : (⨆ m, valueIndex (g m)) < valueIndex v := lt_of_not_ge hlt
    have hA := hlt'.trans (valueIndex_lt_answer v)
    let w := enumValue n _ hA
    have hw : ∀ m, g m < w := fun m => by
      rw [← idx_lt, valueIndex_enumValue]
      exact valueIndex_lt_iSup hg m
    have := (valueIndex_le_iff _ _).2 (hv.2 hw)
    rw [valueIndex_enumValue] at this
    exact (not_le.2 hlt') this
  · intro hv
    refine ⟨fun m => ?_, fun w hw => ?_⟩
    · rw [← idx_lt, hv]; exact valueIndex_lt_iSup hg m
    · rw [← idx_le, hv]
      exact Ordinal.iSup_le fun m => ((valueIndex_lt_iff _ _).2 (hw m)).le

/-- **Successor law.** The next image value after `v` sits at position `ι v + 1`. -/
theorem isLeast_gt_iff_valueIndex {n : ℕ} (v v' : canonicalRange n) :
    IsLeast {w : canonicalRange n | v < w} v' ↔ valueIndex v' = valueIndex v + 1 := by
  constructor
  · intro hv
    have h1 : valueIndex v + 1 ≤ valueIndex v' :=
      Order.add_one_le_of_lt ((valueIndex_lt_iff _ _).2 hv.1)
    refine le_antisymm ?_ h1
    have hA := h1.trans_lt (valueIndex_lt_answer v')
    have hw : v < enumValue n _ hA := by
      rw [← idx_lt, valueIndex_enumValue]; exact Order.lt_add_one_iff.2 le_rfl
    have := (valueIndex_le_iff _ _).2 (hv.2 hw)
    rwa [valueIndex_enumValue] at this
  · intro hv
    refine ⟨?_, fun w hw => ?_⟩
    · show v < v'
      rw [← idx_lt, hv]; exact Order.lt_add_one_iff.2 le_rfl
    · rw [← idx_le, hv]
      exact Order.add_one_le_of_lt ((valueIndex_lt_iff _ _).2 hw)

/-- **Zero law.** The least image value sits at position `0`. -/
theorem isLeast_univ_iff_valueIndex {n : ℕ} (v : canonicalRange n) :
    IsLeast (Set.univ : Set (canonicalRange n)) v ↔ valueIndex v = 0 := by
  constructor
  · intro hv
    have hA : (0 : Ord) < canonicalAnswer n :=
      zero_le.trans_lt (valueIndex_lt_answer v)
    have := (valueIndex_le_iff _ _).2 (hv.2 (Set.mem_univ (enumValue n 0 hA)))
    rw [valueIndex_enumValue] at this
    exact le_antisymm this zero_le
  · intro hv
    refine ⟨Set.mem_univ _, fun w _ => ?_⟩
    rw [← idx_le, hv]; exact zero_le

/-! ### 3. The raw-supremum formulation at order two -/

/-- The supremum of a sequence of order-two values with no largest term is not a value
(it is a strict limit of hard walls, A-R1043). -/
theorem iSup_not_mem_of_noMax {g : ℕ → canonicalRange 2} (hg : NoMax g) :
    (⨆ m, (g m).val) ∉ canonicalRange 2 := by
  have hR := RnWilken313.presents_rows
  have hlt : ∀ m, (g m).val < ⨆ k, (g k).val := fun m => by
    obtain ⟨m', hm'⟩ := hg m
    exact (show (g m).val < (g m').val from hm').trans_le
      (Ordinal.le_iSup (fun k => (g k).val) m')
  have hwall : ∀ m, RnSerialCalibration.HardWall RnWilken313.rows (g m).val := fun m => by
    obtain ⟨c, hc, hcv⟩ := (g m).property
    have hV := RnCodedMinima.codeValue_valueIs hR hc
    rw [RnCodedMinima.codeValue_eq_canonical hR hc, hcv] at hV
    exact RnHardWall.hardWall_of_valueIs hR (show (1 : ℕ) ≤ 2 by decide) (fun _ _ hk => hk) hc hV
  have hlim : RnHardWall.IsLimitOfHardWalls RnWilken313.rows (⨆ k, (g k).val) := by
    refine ⟨zero_le.trans_lt (hlt 0), fun α hα => ?_⟩
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hα
    exact ⟨(g m).val, hm, hlt m, hwall m⟩
  rintro ⟨c, hc, heq⟩
  have hV := RnCodedMinima.codeValue_valueIs hR hc
  rw [RnCodedMinima.codeValue_eq_canonical hR hc, heq] at hV
  exact RnHardWall.not_valueIs_of_limit_hardWalls hR (show (1 : ℕ) ≤ 2 by decide)
    (fun _ _ hk => hk) hlim hc hV

/-- **Gemini's formulation.** At order two, "least value strictly above every term" and
"least value strictly above the raw supremum" coincide for sequences with no largest term. -/
theorem isLeastAbove_iff_iSup {g : ℕ → canonicalRange 2} (hg : NoMax g) (v : canonicalRange 2) :
    IsLeastAbove g v ↔ IsLeast {w : canonicalRange 2 | (⨆ m, (g m).val) < w.val} v := by
  have hset : {w : canonicalRange 2 | ∀ m, g m < w} =
      {w : canonicalRange 2 | (⨆ m, (g m).val) < w.val} := by
    ext w
    constructor
    · intro hw
      have hle : (⨆ m, (g m).val) ≤ w.val := Ordinal.iSup_le fun m => (hw m).le
      rcases hle.lt_or_eq with h | h
      · exact h
      · exact absurd (h ▸ w.property) (iSup_not_mem_of_noMax hg)
    · intro hw m
      exact (Ordinal.le_iSup (fun k => (g k).val) m).trans_lt hw
  unfold IsLeastAbove
  rw [hset]

/-! ### 4. General encoders of rank-graded source classes -/

section Encoders

variable {S : Type*} {n : ℕ}

/-- **General lower bound.** If the source class `D` is closed downward in rank, every
encoder that is strictly monotone in rank on `D` places each source at or above its
rank. No continuity is assumed. -/
theorem index_ge_rank (r : S → Ord) (D : Set S)
    (hdown : ∀ s ∈ D, ∀ β < r s, ∃ t ∈ D, r t = β)
    (H : S → canonicalRange n) (hH : ∀ s ∈ D, ∀ t ∈ D, r s < r t → H s < H t) :
    ∀ s ∈ D, r s ≤ valueIndex (H s) := by
  suffices key : ∀ α : Ord, ∀ s ∈ D, r s = α → α ≤ valueIndex (H s) from
    fun s hs => key _ s hs rfl
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro s hs hrs
    apply le_of_forall_lt
    intro β hβ
    obtain ⟨t, ht, hrt⟩ := hdown s hs β (hrs ▸ hβ)
    have h1 := ih β hβ t ht hrt
    have h2 : valueIndex (H t) < valueIndex (H s) :=
      (valueIndex_lt_iff _ _).2 (hH t ht s hs (hrt ▸ hrs ▸ hβ))
    exact h1.trans_lt h2

/-- Every rank of a downward-closed class with a strictly monotone encoder lies below the
complete-image order type. -/
theorem rank_lt_answer_of_strictMono (r : S → Ord) (D : Set S)
    (hdown : ∀ s ∈ D, ∀ β < r s, ∃ t ∈ D, r t = β)
    (H : S → canonicalRange n) (hH : ∀ s ∈ D, ∀ t ∈ D, r s < r t → H s < H t)
    {s : S} (hs : s ∈ D) : r s < canonicalAnswer n :=
  (index_ge_rank r D hdown H hH s hs).trans_lt (valueIndex_lt_answer _)

/-- **Pointwise leastness.** The position-faithful encoder lies below every strictly
monotone encoder of a downward-closed class. -/
theorem enumValue_le_of_strictMono (r : S → Ord) (D : Set S)
    (hdown : ∀ s ∈ D, ∀ β < r s, ∃ t ∈ D, r t = β)
    (H : S → canonicalRange n) (hH : ∀ s ∈ D, ∀ t ∈ D, r s < r t → H s < H t)
    {s : S} (hs : s ∈ D) (h : r s < canonicalAnswer n) : enumValue n (r s) h ≤ H s := by
  rw [← idx_le, valueIndex_enumValue]
  exact index_ge_rank r D hdown H hH s hs

/-- **Fixed-assignment obstruction.** If a strictly monotone encoder of a downward-closed
class assigns `v` to `s`, then `rank s ≤ ι v`.  Any prescribed value strictly below the
rank-th position therefore admits no strictly monotone extension. -/
theorem no_strictMono_extension (r : S → Ord) (D : Set S)
    (hdown : ∀ s ∈ D, ∀ β < r s, ∃ t ∈ D, r t = β)
    {s : S} (hs : s ∈ D) (v : canonicalRange n) (hv : valueIndex v < r s) :
    ¬ ∃ H : S → canonicalRange n, (∀ s ∈ D, ∀ t ∈ D, r s < r t → H s < H t) ∧ H s = v := by
  rintro ⟨H, hH, rfl⟩
  exact (not_le.2 hv) (index_ge_rank r D hdown H hH s hs)

end Encoders

end LogicUnity.CrossRepo.RnEncoderCore

#print axioms LogicUnity.CrossRepo.RnEncoderCore.isLeastAbove_iff_valueIndex
#print axioms LogicUnity.CrossRepo.RnEncoderCore.isLeastAbove_iff_iSup
#print axioms LogicUnity.CrossRepo.RnEncoderCore.index_ge_rank
#print axioms LogicUnity.CrossRepo.RnEncoderCore.no_strictMono_extension
