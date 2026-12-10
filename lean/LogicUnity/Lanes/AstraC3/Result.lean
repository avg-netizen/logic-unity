import LogicUnity.Lanes.AstraC3.ExactResidual
import LogicUnity.Lanes.AstraC3.ProductRank
import LogicUnity.Lanes.AstraC3.SquareSpectrum
import LogicUnity.TrackC.ProofsTrim

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

/-- Original digit ranks in the order binary zero, binary one, then ternary zero, one, two. -/
def finalRanks : List (List ℕ) := [
  [4,4,3,3,3], [4,3,4,3,3], [4,3,3,3,3], [3,4,3,3,4],
  [3,4,3,3,3], [3,3,4,3,3], [3,3,3,3,3]]

theorem strict_seven_signatures (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) : digitRanks I ∈ finalRanks := by
  have h9 := strict_rank_signatures I h00 hw hs
  have reg {s} (h : (leading I s).det ≠ 0) : (leading I s).rank = 4 := by
    simpa using (leading I s).rank_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  have sk {s} (h : (leading I s).det = 0) (hd : IsDigit s) :=
    rank_three_of_singular h (strict_rank_ge_three I hw h00 hs hd)
  have b3 : (leading I .d1).rank = 3 := sk (by
    by_contra b; exact no_strict_of_regular_middle I h00 hw b r hs) trivial
  have b : digitRanks I ≠ [3,3,3,4,3] := by
    intro e
    change [_,_,_,(leading I .d1).rank,_] = _ at e
    simp [b3] at e
  have c : digitRanks I ≠ [3,3,3,3,4] := by
    intro e
    change [(leading I .f).rank,(leading I .t).rank,(leading I .d0).rank,(leading I .d1).rank,(leading I .d2).rank] = _ at e
    simp only [List.cons.injEq,and_true] at e
    have t0 : (leading I .t).det = 0 := by by_contra ht; have z := reg ht; omega
    have c4 : (leading I .d2).det ≠ 0 := by intro hc; have z := sk hc trivial; omega
    exact no_strict_of_c_regular_t_singular I h00 hw c4 t0 r hs
  simp only [survivingRanks,finalRanks,List.mem_cons,List.not_mem_nil,or_false] at h9 ⊢
  tauto

private theorem product_image_same {P M N : Block} (eq : blockImage M = blockImage N) :
    blockImage (P*M) = blockImage (P*N) := by
  simp only [blockImage,Matrix.mulVecLin_mul,LinearMap.range_comp] at eq ⊢
  rw [eq]

/-- On exact leading blocks strictness requires one of the two mixed products to lose a rank. -/
theorem strict_exact_two_products (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I) :
    digitRanks I = [3,3,3,3,3] ∧
      ((leading I .f * leading I .d2).rank ≤ 2 ∨ (leading I .t * leading I .d0).rank ≤ 2) := by
  obtain ⟨ranks,drop⟩ := strict_exact_residual I h00 hw hs rel
  refine ⟨ranks,?_⟩
  let G := leading I
  change [(G .f).rank,(G .t).rank,(G .d0).rank,(G .d1).rank,(G .d2).rank] = _ at ranks
  simp only [List.cons.injEq,and_true] at ranks
  rcases drop with fc | ta | ⟨fb,_⟩
  · exact Or.inl fc
  · exact Or.inr ta
  by_cases small : (G .f * G .d2).rank ≤ 2
  · exact Or.inl small
  have bound := Matrix.rank_mul_le_left (G .f) (G .d2)
  have eq : (G .f * G .d2).rank = 3 := by omega
  have bf : (G .d1 * G .f).rank = 3 := rel.f2 ▸ eq
  have im : blockImage (G .f) = blockImage (G .d1) :=
    (product_image_of_rank (eq.trans ranks.1.symm)).symm.trans
      ((congrArg blockImage rel.f2).trans (product_image_of_rank (bf.trans ranks.2.2.2.1.symm)))
  have prod := product_image_same (P:=G .f) im
  have er : (G .f * G .f).rank = (G .f * G .d1).rank :=
    congrArg (fun U : Submodule ℝ V4 => Module.finrank ℝ U) prod
  have sq := strict_square_f_rank I hw h00 hs
  change 3 ≤ ((G .f)^2).rank at sq
  change (G .f * G .d1).rank ≤ 2 at fb
  rw [pow_two,er] at sq
  omega

/-- In the exact-leading branch the lost dimension is exactly one further rank. -/
theorem strict_exact_rank_two (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I) :
    digitRanks I = [3,3,3,3,3] ∧
      ((leading I .f * leading I .d2).rank = 2 ∨ (leading I .t * leading I .d0).rank = 2) := by
  obtain ⟨ranks,d⟩ := strict_exact_two_products I h00 hw hs rel
  refine ⟨ranks,?_⟩
  change [(leading I .f).rank,(leading I .t).rank,(leading I .d0).rank,(leading I .d1).rank,(leading I .d2).rank] = _ at ranks
  simp only [List.cons.injEq,and_true] at ranks
  rcases d with l | h
  · exact Or.inl (l.antisymm (product_rank_two ranks.1 ranks.2.2.2.2))
  · exact Or.inr (h.antisymm (product_rank_two ranks.2.1 ranks.2.2.1))

/-- The explicit family to which the unrestricted dimension-four question reduces. -/
def remainingFamily (I : MatrixInterp 4) : Prop :=
  digitRanks I ∈ finalRanks ∧
  3 ≤ ((leading I .f)^2).rank ∧ 3 ≤ (componentDigit I .f).rank ∧
  (((leading I .d0).det ≠ 0 ∨ (leading I .d2).det ≠ 0) →
    (componentDigit I .f).rank ≠ (componentDigit I .t).rank) ∧
  (ExactLeading I → digitRanks I = [3,3,3,3,3] ∧
    ((leading I .f * leading I .d2).rank = 2 ∨ (leading I .t * leading I .d0).rank = 2))

theorem strict_dim4_residual (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) : remainingFamily I :=
  ⟨strict_seven_signatures I h00 hw hs, strict_square_f_rank I hw h00 hs,
    strict_compressed_f_rank I h00 hw hs,
    fun ep eq => no_strict_of_endpoint_equal_ranks I hw h00 ep eq r hs, strict_exact_rank_two I h00 hw hs⟩

theorem dim4_no_strict_iff_residual : NoStrict 4 ↔
    ∀ I : MatrixInterp 4, (∀ s, 1 ≤ I.mat s 0 0) → I.WeaklyOrients →
      remainingFamily I → ∀ r, ¬ I.StrictlyOrients r := by
  constructor
  · intro h I h00 hw _; exact h I h00 hw
  · intro h I h00 hw r hs
    exact h I h00 hw (strict_dim4_residual I h00 hw hs) r hs

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.strict_seven_signatures
#print axioms LogicUnity.Lanes.AstraC3.strict_exact_two_products
#print axioms LogicUnity.Lanes.AstraC3.strict_exact_rank_two
#print axioms LogicUnity.Lanes.AstraC3.strict_dim4_residual
#print axioms LogicUnity.Lanes.AstraC3.dim4_no_strict_iff_residual
