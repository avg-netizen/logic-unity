import LogicUnity.Lanes.OpusC16.CaseSplit

namespace LogicUnity.Lanes.OpusC16
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.OpusC13 Matrix
noncomputable section

/-- A line containing a nonzero vector of S lies in S. -/
theorem line_le_of_mem {K S : Submodule ℝ V4} (fk : Module.finrank ℝ K = 1) {w : V4}
    (wK : w ∈ K) (wS : w ∈ S) (w0 : w ≠ 0) : K ≤ S := by
  have ne : K ⊓ S ≠ ⊥ := fun h => w0 ((Submodule.mem_bot ℝ).mp (h ▸ ⟨wK, wS⟩))
  have pos : Module.finrank ℝ ↥(K ⊓ S) ≠ 0 := fun z => ne (Submodule.finrank_eq_zero.mp z)
  have up : Module.finrank ℝ ↥(K ⊓ S) ≤ 1 := fk ▸ Submodule.finrank_mono inf_le_left
  exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega))

/-- Case (b) of branch (i), subbranch rank(TA) = 3: if ker T ⊆ im F then ker A ⊆ im A,
so rank(A²) ≤ 2 (A = leading block of d0). -/
theorem strict_exact_case_b_square_a (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I)
    (fc : (leading I .f * leading I .d2).rank = 2) (ta : (leading I .t * leading I .d0).rank = 3)
    (hb : blockKer (leading I .t) ≤ blockImage (leading I .f)) :
    blockKer (leading I .d0) ≤ blockImage (leading I .d0) ∧
      (leading I .d0 * leading I .d0).rank ≤ 2 := by
  let G := leading I
  change blockKer (G .t) ≤ blockImage (G .f) at hb
  change blockKer (G .d0) ≤ blockImage (G .d0) ∧ (G .d0 * G .d0).rank ≤ 2
  obtain ⟨-, kAT, -, -, -, -, kB, -⟩ :=
    strict_exact_branch_one_subspaces I h00 hw hs rel fc ta
  obtain ⟨ranks,_⟩ := strict_exact_rank_two I h00 hw hs rel
  change [(G .f).rank,(G .t).rank,(G .d0).rank,(G .d1).rank,(G .d2).rank] = _ at ranks
  simp only [List.cons.injEq,and_true] at ranks
  obtain ⟨rF,rT,rA,rB,rC⟩ := ranks
  have sq := strict_square_f_rank I hw h00 hs
  change 3 ≤ ((G .f)^2).rank at sq
  rw [pow_two] at sq
  have up := Matrix.rank_mul_le_left (G .f) (G .f)
  have disj := ker_inf_image_of_square (F := G .f) (by omega)
  obtain ⟨mB, -, mA⟩ := kernel_maps rel
  have fkF : Module.finrank ℝ (blockKer (G .f)) = 1 := by have := rank_add_ker (G .f); omega
  have fkA : Module.finrank ℝ (blockKer (G .d0)) = 1 := by have := rank_add_ker (G .d0); omega
  -- a nonzero f ∈ ker F
  obtain ⟨f, fK, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => by rw [h, finrank_bot] at fkF; exact absurd fkF (by norm_num))
  have notIm : ∀ v, v ∈ blockKer (G .f) → v ∈ blockImage (G .f) → v = 0 := fun v a b => by
    have : v ∈ blockKer (G .f) ⊓ blockImage (G .f) := ⟨a, b⟩
    rw [disj] at this; exact this
  let k := (G .d1).mulVecLin f
  have kT : k ∈ blockKer (G .t) := mB f fK
  have k0 : k ≠ 0 := fun h => f0 (notIm f fK (kB (LinearMap.mem_ker.mpr h)))
  have kF : k ∈ blockImage (G .f) := hb kT
  have fk0 : (G .f).mulVecLin k ≠ 0 := fun h => k0 (notIm k (LinearMap.mem_ker.mpr h) kF)
  have fkA : (G .f).mulVecLin k ∈ blockKer (G .d0) := mA k (kAT ▸ kT)
  have fkIm : (G .f).mulVecLin k ∈ blockImage (G .d0) := by
    refine ⟨(G .t).mulVecLin f, ?_⟩
    change (G .d0).mulVecLin ((G .t).mulVecLin f) = (G .f).mulVecLin ((G .d1).mulVecLin f)
    rw [← mulVecLin_mul_apply, ← mulVecLin_mul_apply, rel.f1]
  have le := line_le_of_mem fkA fkA fkIm fk0
  refine ⟨le, ?_⟩
  have upA := Matrix.rank_mul_le_left (G .d0) (G .d0)
  by_contra h
  have d := ker_inf_image_of_square (F := G .d0) (by omega)
  have : (G .f).mulVecLin k ∈ blockKer (G .d0) ⊓ blockImage (G .d0) := ⟨fkA, fkIm⟩
  rw [d] at this
  exact fk0 this

end
end LogicUnity.Lanes.OpusC16

#print axioms LogicUnity.Lanes.OpusC16.line_le_of_mem
#print axioms LogicUnity.Lanes.OpusC16.strict_exact_case_b_square_a
