-- Origin: logic-unity, module LogicUnity.CrossRepo.RnIndexOmegaOmega; 73 of 448 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import LogicUnity.CrossRepo.RnIndexCalibrationEpsilon
import LogicUnity.CrossRepo.RnKappaIndexValue

/-! # RnIndexOmegaOmega

13 of the 32 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnIndexOmegaOmega:
`idxBelow`, `succ_valueIndex_le_idxBelow`, `idxBelow_le_of`, `exists_lt_of_lt_idxBelow`, `idxBelow_mono`,
`idxBelow_le_val`, `idxBelow_eq_valueIndex`, `lt_root_of_canonical_lt`, `idxBelow_eq_root`,
`idxBelow_lt_of_lt_root`, `idxBelow_pos_of_pos`.
-/

namespace LogicUnity.CrossRepo.RnIndexOmegaOmega

open OriginalProblems.Patterns Ordinal Proofs.N61

open Alexander313.Carlson (coreBound)

open LogicUnity.TrackA

open LogicUnity.CrossRepo.RnCanonicalValueLimit

open LogicUnity.CrossRepo.RnEncoderCore

open LogicUnity.CrossRepo.RnKappaIndex

open scoped Ordinal

variable {rows : Rows}

/-! ### 1. Order type of canonical values strictly below `x` -/

/-- The set of successor value-indices of canonical values strictly below `x`. -/
def idxSet (x : Ord) : Set Ord :=
  {α : Ord | ∃ w : canonicalRange 2, w.1 < x ∧ α = Order.succ (valueIndex w)}

theorem idxSet_bddAbove (x : Ord) : BddAbove (idxSet x) := by
  refine ⟨canonicalAnswer 2, ?_⟩
  rintro α ⟨w, -, rfl⟩
  exact Order.succ_le_of_lt (valueIndex_lt_answer w)

/-- Order type of canonical values strictly below `x`. -/
noncomputable def idxBelow (x : Ord) : Ord := sSup (idxSet x)

theorem succ_valueIndex_le_idxBelow {w : canonicalRange 2} {x : Ord} (hw : w.1 < x) :
    Order.succ (valueIndex w) ≤ idxBelow x :=
  le_csSup (idxSet_bddAbove x) ⟨w, hw, rfl⟩

theorem idxBelow_le_of {x β : Ord}
    (h : ∀ w : canonicalRange 2, w.1 < x → Order.succ (valueIndex w) ≤ β) :
    idxBelow x ≤ β := by
  by_cases hne : (idxSet x).Nonempty
  · refine csSup_le hne ?_
    rintro α ⟨w, hw, rfl⟩
    exact h w hw
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [idxBelow, hne]

theorem exists_lt_of_lt_idxBelow {x α : Ord} (hα : α < idxBelow x) :
    ∃ w : canonicalRange 2, w.1 < x ∧ α < Order.succ (valueIndex w) := by
  have hne : (idxSet x).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [idxBelow, hemp] at hα
  obtain ⟨γ, ⟨w, hw, rfl⟩, hαγ⟩ := exists_lt_of_lt_csSup hne hα
  exact ⟨w, hw, hαγ⟩

theorem idxBelow_mono {x y : Ord} (hxy : x ≤ y) : idxBelow x ≤ idxBelow y :=
  idxBelow_le_of fun _ hw => succ_valueIndex_le_idxBelow (hw.trans_le hxy)

theorem idxBelow_le_val (x : Ord) : idxBelow x ≤ x :=
  idxBelow_le_of fun w hw =>
    Order.succ_le_of_lt ((RnIndexCalibration.valueIndex_le_val w).trans_lt hw)

theorem idxBelow_eq_valueIndex (v : canonicalRange 2) : idxBelow v.1 = valueIndex v := by
  apply le_antisymm
  · exact idxBelow_le_of fun w hw =>
      Order.succ_le_of_lt ((valueIndex_lt_iff w v).2 hw)
  · refine le_of_forall_lt fun α hα => ?_
    obtain ⟨w, hw⟩ := valueIndex_surjective_below (hα.trans (valueIndex_lt_answer v))
    have hlt : valueIndex w < valueIndex v := by rw [hw]; exact hα
    have hwv : w.1 < v.1 := (valueIndex_lt_iff w v).1 hlt
    rw [← hw]
    exact (Order.lt_succ (valueIndex w)).trans_le (succ_valueIndex_le_idxBelow hwv)

theorem lt_root_of_canonical_lt (hR : presents (· ≤ 2) false rows)
    {w : canonicalRange 2} {x : Ord} (hwx : w.1 < x) :
    w.1 < root (rows 1) x := by
  by_contra hle
  push Not at hle
  exact canonical_hardWall hR w (root (rows 1) x) hle x hwx (root_mem (laws hR) x)

theorem idxBelow_eq_root (hR : presents (· ≤ 2) false rows) (x : Ord) :
    idxBelow x = idxBelow (root (rows 1) x) := by
  apply le_antisymm
  · exact idxBelow_le_of fun w hw =>
      succ_valueIndex_le_idxBelow (lt_root_of_canonical_lt hR hw)
  · exact idxBelow_mono (root_le (laws hR) x)

/-- **Strictness below the root.** If `x < coreBound` and `y < root (rows 1) x`, then
`idxBelow y < idxBelow x`. -/
theorem idxBelow_lt_of_lt_root (hR : presents (· ≤ 2) false rows) {x y : Ord}
    (hx : x < coreBound) (hy : y < root (rows 1) x) :
    idxBelow y < idxBelow x := by
  have hry : root (rows 1) y < root (rows 1) x := (root_le (laws hR) y).trans_lt hy
  obtain ⟨H', hW', hHlt, hHroot⟩ :=
    exists_wall_of_min_lt_root (laws hR) (closed hR) (root_min (laws hR) y) hry
  let w' : canonicalRange 2 :=
    ⟨H', (mem_canonicalRange_iff hR).2 ⟨hHlt.trans hx, hW'⟩⟩
  have heq : idxBelow y = valueIndex w' := by
    rw [idxBelow_eq_root hR y, ← hHroot, ← idxBelow_eq_root hR H', idxBelow_eq_valueIndex w']
  rw [heq]
  exact (Order.lt_succ (valueIndex w')).trans_le (succ_valueIndex_le_idxBelow hHlt)

theorem idxBelow_pos_of_pos {x : Ord} (hx : 0 < x) : 0 < idxBelow x := by
  let z : canonicalRange 2 := ⟨0, RnIndexCalibration.zero_mem RnIndexCalibration.P_mem⟩
  exact (zero_le.trans_lt (Order.lt_succ (valueIndex z))).trans_le (succ_valueIndex_le_idxBelow hx)

end LogicUnity.CrossRepo.RnIndexOmegaOmega
