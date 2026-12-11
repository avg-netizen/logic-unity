import LogicUnity.Lanes.AstraC4.DifferenceSpaceFinite
import LogicUnity.Lanes.AstraC4.MarkedDegreeFinite

/-!
# Bounded word tests in the original marked matrix interface

The finite C-R24 generators preserve every affine coordinate and both marker
matrices. A degree-`D` claim in affine dimension `d` is equivalent to checking
the actual coefficients on masks of length at most `(d+1)*(D+2)-1`.
-/

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC

variable {d : ℕ}

/-- A finite, explicit coefficient test for the original `BitDegree` predicate. -/
theorem bitDegree_iff_bounded_words (I : MatrixInterp d) (D : ℕ) :
    BitDegree I D ↔ ∀ m : List Bool, D < m.count true →
      m.length ≤ (d + 1) * (D + 2) - 1 → I.coef m = 0 := by
  have hrank : Module.finrank ℝ (Fin (d + 1) → ℝ) = d + 1 := by simp
  have hn : 0 < Module.finrank ℝ (Fin (d + 1) → ℝ) := by simp
  have h := DifferenceSpace.degreeLE_iff_bounded_words
    (I.mat .f).mulVecLin (I.mat .t - I.mat .f).mulVecLin
    (leftMarkerFunctional I) (rightMarkerColumn I) hn D
  simpa only [degreeLE_iff_bitDegree, marked_word_eq_coef, hrank] using h

/-- The existence of any finite degree bound has a single bounded-word test. -/
theorem finite_bitDegree_iff_bounded_words (I : MatrixInterp d) :
    (∃ D, BitDegree I D) ↔ ∀ m : List Bool, d < m.count true →
      m.length ≤ (d + 1) * (d + 2) - 1 → I.coef m = 0 := by
  rw [finite_bitDegree_iff, bitDegree_iff_bounded_words]

/-- Every strict real dimension-four candidate has an actual nonzero marked
coefficient with at least five differences and a mask of length at most 29. -/
theorem strict_dim4_short_difference_witness (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    {r : Rule} (hs : I.StrictlyOrients r) :
    ∃ m : List Bool, m.length ≤ 29 ∧ 5 ≤ m.count true ∧ I.coef m ≠ 0 := by
  have hd : ¬ BitDegree I 4 := by
    intro h
    exact Moments4.no_strict_of_bitDegree4 I hw h00 h r hs
  rw [bitDegree_iff_bounded_words] at hd
  push Not at hd
  obtain ⟨m, hm, hl, hc⟩ := hd
  exact ⟨m, by norm_num at hl; exact hl, by omega, hc⟩

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.bitDegree_iff_bounded_words
#print axioms LogicUnity.Lanes.AstraC4.finite_bitDegree_iff_bounded_words
#print axioms LogicUnity.Lanes.AstraC4.strict_dim4_short_difference_witness
