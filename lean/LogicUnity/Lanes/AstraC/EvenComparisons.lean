import LogicUnity.Lanes.AstraC.SuffixComparisons
import Mathlib.Tactic.LinearCombination

namespace LogicUnity.Lanes.AstraC

open LogicUnity.TrackC

variable (I : MatrixInterp 3) (x y : List Sym)

/-- Eliminate the odd powers by multiplying the characteristic polynomial P(X)
by -P(-X). This uses only the cubic recurrence, including at repeated roots. -/
theorem difference_even_cubic (k : ℕ) :
    difference I x y (k+6) =
      (trace3 (I.mat .f)^2 - 2 * minors3 (I.mat .f)) * difference I x y (k+4) -
      (minors3 (I.mat .f)^2 - 2 * trace3 (I.mat .f) * determinant3 (I.mat .f)) *
        difference I x y (k+2) + determinant3 (I.mat .f)^2 * difference I x y k := by
  linear_combination difference_cubic I x y (k+3) +
    trace3 (I.mat .f) * difference_cubic I x y (k+2) +
    minors3 (I.mat .f) * difference_cubic I x y (k+1) +
    determinant3 (I.mat .f) * difference_cubic I x y k

/-- In the remaining sign case a fourth, alternating comparison at even-spaced
exponents would settle unrestricted dimension three. -/
theorem dim3_no_strict_of_even_comparisons (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (k : ℕ) (h0 : Rewrites (frame k y) (frame k x))
    (h2 : Rewrites (frame (k+2) x) (frame (k+2) y))
    (h4 : Rewrites (frame (k+4) y) (frame (k+4) x))
    (path : List (Rule × ℕ))
    (hrun : runDerivation path (frame (k+6) x) = some (frame (k+6) y))
    (pos : Rule → ℕ) (hmem : ∀ r, (r, pos r) ∈ path) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  obtain ⟨hm, hd⟩ := dim3_strict_residual I h00 hw hs
  have ht : 0 ≤ trace3 (I.mat .f) :=
    add_nonneg (add_nonneg (I.nonneg _ _ _) (I.nonneg _ _ _)) (I.nonneg _ _ _)
  have hc1 : 0 ≤ trace3 (I.mat .f)^2 - 2 * minors3 (I.mat .f) := by
    linarith [sq_nonneg (trace3 (I.mat .f))]
  have hc2 : 0 ≤ minors3 (I.mat .f)^2 - 2 * trace3 (I.mat .f) * determinant3 (I.mat .f) := by
    nlinarith only [sq_nonneg (minors3 (I.mat .f)), mul_nonpos_of_nonneg_of_nonpos ht hd.le]
  have d0 : difference I x y k ≤ 0 := sub_nonpos.mpr (I.rewrites_matGE hw h0 0 3)
  have d2 : 0 ≤ difference I x y (k+2) := sub_nonneg.mpr (I.rewrites_matGE hw h2 0 3)
  have d4 : difference I x y (k+4) ≤ 0 := sub_nonpos.mpr (I.rewrites_matGE hw h4 0 3)
  have d6 : difference I x y (k+6) ≤ 0 := by
    rw [difference_even_cubic]
    exact add_nonpos (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hc1 d4).trans (mul_nonneg hc2 d2)))
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) d0)
  exact no_strict_of_cert I hw h00 path _ _ hrun pos hmem (sub_nonpos.mp d6) r hs

end LogicUnity.Lanes.AstraC

#print axioms LogicUnity.Lanes.AstraC.difference_even_cubic
#print axioms LogicUnity.Lanes.AstraC.dim3_no_strict_of_even_comparisons
