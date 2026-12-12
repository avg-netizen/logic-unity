import LogicUnity.Lanes.OpusC13.CrossRank

namespace LogicUnity.Lanes.OpusC16
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.OpusC13 Matrix
noncomputable section

abbrev blockKer (M : Block) := LinearMap.ker M.mulVecLin

theorem rank_add_ker (M : Block) : M.rank + Module.finrank ℝ (blockKer M) = 4 := by
  have total := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at total
  exact total

/-- If rank(NM) = rank M then ker(NM) = ker M. -/
theorem ker_mul_eq {M N : Block} (h : (N*M).rank = M.rank) : blockKer (N*M) = blockKer M := by
  have le : blockKer M ≤ blockKer (N*M) := by
    intro v hv
    simp only [blockKer, LinearMap.mem_ker, Matrix.mulVecLin_mul, LinearMap.comp_apply] at hv ⊢
    rw [hv, map_zero]
  have a := rank_add_ker M
  have b := rank_add_ker (N*M)
  exact (Submodule.eq_of_le_of_finrank_eq le (by omega)).symm

/-- Maps with the same kernel have equal-rank right products. -/
theorem rank_mul_of_ker_eq {M M' : Block} (N : Block) (h : blockKer M = blockKer M') :
    (M*N).rank = (M'*N).rank := by
  have k : blockKer (M*N) = blockKer (M'*N) := by
    simp only [blockKer, Matrix.mulVecLin_mul, LinearMap.ker_comp] at h ⊢
    rw [h]
  have a := rank_add_ker (M*N)
  have b := rank_add_ker (M'*N)
  rw [k] at a
  omega

/-- Corank-one M, N with rank(MN) = 2: ker M ⊆ im N. -/
theorem ker_le_image_of_rank {M N : Block} (m : M.rank = 3) (n : N.rank = 3)
    (mn : (M*N).rank = 2) : blockKer M ≤ blockImage N := by
  by_contra hle
  have fk : Module.finrank ℝ (blockKer M) = 1 := by have := rank_add_ker M; omega
  have bot : blockKer M ⊓ blockImage N = ⊥ := by
    by_contra ne
    apply hle
    have pos : Module.finrank ℝ ↥(blockKer M ⊓ blockImage N) ≠ 0 :=
      fun z => ne (Submodule.finrank_eq_zero.mp z)
    have up : Module.finrank ℝ ↥(blockKer M ⊓ blockImage N) ≤ 1 :=
      fk ▸ Submodule.finrank_mono inf_le_left
    have e := Submodule.eq_of_le_of_finrank_eq (inf_le_left : blockKer M ⊓ blockImage N ≤ _)
      (by omega)
    exact inf_eq_left.mp e
  have k : blockKer (M*N) = blockKer N := by
    apply le_antisymm
    · intro v hv
      have hv' : M.mulVecLin (N.mulVecLin v) = 0 := by
        simpa [blockKer, Matrix.mulVecLin_mul] using hv
      have mem : N.mulVecLin v ∈ blockKer M ⊓ blockImage N :=
        Submodule.mem_inf.mpr ⟨hv', LinearMap.mem_range_self _ _⟩
      rw [bot] at mem
      exact LinearMap.mem_ker.mpr ((Submodule.mem_bot ℝ).mp mem)
    · intro v hv
      simp only [blockKer, LinearMap.mem_ker, Matrix.mulVecLin_mul, LinearMap.comp_apply] at hv ⊢
      rw [hv, map_zero]
  have a := rank_add_ker (M*N)
  have b := rank_add_ker N
  rw [k] at a
  omega

/-- Pure algebra of branch (i), subbranch rank(TA) = 3 (all digits of rank 3, rank T² = 2):
ker A = ker T, and rank(AT) = rank(FB) = 2. -/
theorem branch_one_kernels {F T A B C : Block} (rel : RadixRelations F T A B C)
    (rT : T.rank = 3) (rA : A.rank = 3)
    (ta : (T*A).rank = 3) (tt : (T*T).rank = 2) :
    blockKer A = blockKer T ∧ (A*T).rank = 2 ∧ (F*B).rank = 2 := by
  have k1 : blockKer (T*A) = blockKer A := ker_mul_eq (ta.trans rA.symm)
  have bt : (B*T).rank = 3 := by rw [← rel.t0]; exact ta
  have k2 : blockKer (B*T) = blockKer T := ker_mul_eq (bt.trans rT.symm)
  have kAT : blockKer A = blockKer T := by rw [← k1, ← k2, rel.t0]
  have at2 : (A*T).rank = 2 := (rank_mul_of_ker_eq T kAT).trans tt
  refine ⟨kAT, at2, ?_⟩
  rw [rel.f1]; exact at2

/-- Branch (i), subbranch rank(TA) = 3, of a strict exact-leading interpretation
(F,T,A,B,C = leading blocks of f,t,d0,d1,d2). With W = im T:
im T = im B, ker A = ker T, rank(AT) = rank(FB) = 2, and the subspace facts
ker T ⊆ W, ker F ⊆ W, ker B ⊆ im F, ker C ⊆ im F. -/
theorem strict_exact_branch_one_subspaces (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I)
    (fc : (leading I .f * leading I .d2).rank = 2) (ta : (leading I .t * leading I .d0).rank = 3) :
    let G := leading I
    blockImage (G .t) = blockImage (G .d1) ∧ blockKer (G .d0) = blockKer (G .t) ∧
    (G .d0 * G .t).rank = 2 ∧ (G .f * G .d1).rank = 2 ∧
    blockKer (G .t) ≤ blockImage (G .t) ∧ blockKer (G .f) ≤ blockImage (G .t) ∧
    blockKer (G .d1) ≤ blockImage (G .f) ∧ blockKer (G .d2) ≤ blockImage (G .f) := by
  intro G
  obtain ⟨ranks,_⟩ := strict_exact_rank_two I h00 hw hs rel
  change [(G .f).rank,(G .t).rank,(G .d0).rank,(G .d1).rank,(G .d2).rank] = _ at ranks
  simp only [List.cons.injEq,and_true] at ranks
  obtain ⟨rF,rT,rA,rB,rC⟩ := ranks
  have tt := strict_exact_fc_ta_branch I h00 hw hs rel fc ta
  change (G .t * G .t).rank = 2 at tt
  obtain ⟨tb,cf⟩ := strict_exact_fc_branch I h00 hw hs rel fc
  change (G .t * G .d1).rank = 2 at tb
  change (G .d2 * G .f).rank = 2 at cf
  change (G .t * G .d0).rank = 3 at ta
  change (G .f * G .d2).rank = 2 at fc
  have bt : (G .d1 * G .t).rank = 3 := rel.t0 ▸ ta
  have ti : blockImage (G .t) = blockImage (G .d1) :=
    (product_image_of_rank (ta.trans rT.symm)).symm.trans
      ((congrArg blockImage rel.t0).trans (product_image_of_rank (bt.trans rB.symm)))
  obtain ⟨kAT, at2, fb⟩ := branch_one_kernels rel rT rA ta tt
  have bf : (G .d1 * G .f).rank = 2 := by rw [← rel.f2]; exact fc
  refine ⟨ti, kAT, at2, fb, ker_le_image_of_rank rT rT tt, ?_,
    ker_le_image_of_rank rB rF bf, ker_le_image_of_rank rC rF cf⟩
  rw [ti]; exact ker_le_image_of_rank rF rB fb

end
end LogicUnity.Lanes.OpusC16

#print axioms LogicUnity.Lanes.OpusC16.ker_mul_eq
#print axioms LogicUnity.Lanes.OpusC16.rank_mul_of_ker_eq
#print axioms LogicUnity.Lanes.OpusC16.ker_le_image_of_rank
#print axioms LogicUnity.Lanes.OpusC16.branch_one_kernels
#print axioms LogicUnity.Lanes.OpusC16.strict_exact_branch_one_subspaces
