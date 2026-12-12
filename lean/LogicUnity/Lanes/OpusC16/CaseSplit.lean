import LogicUnity.Lanes.OpusC16.BranchOne

namespace LogicUnity.Lanes.OpusC16
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.OpusC13 Matrix
noncomputable section

theorem mulVecLin_mul_apply (M N : Block) (v : V4) :
    (M*N).mulVecLin v = M.mulVecLin (N.mulVecLin v) := by
  simp [Matrix.mulVecLin_mul]

/-- A line invariant under F lies in ker F or in im F. -/
theorem line_dichotomy {F : Block} {K : Submodule ℝ V4} (fk : Module.finrank ℝ K = 1)
    (inv : ∀ v ∈ K, F.mulVecLin v ∈ K) : K ≤ blockKer F ∨ K ≤ blockImage F := by
  obtain ⟨v, hv0, hw⟩ := finrank_eq_one_iff'.mp fk
  obtain ⟨c, hc⟩ := hw ⟨F.mulVecLin v.val, inv _ v.prop⟩
  have hc' : c • v.val = F.mulVecLin v.val := congrArg Subtype.val hc
  by_cases c0 : c = 0
  · left
    intro w hwK
    obtain ⟨d, hd⟩ := hw ⟨w, hwK⟩
    have hd' : d • v.val = w := congrArg Subtype.val hd
    rw [LinearMap.mem_ker, ← hd', map_smul, ← hc', c0, zero_smul, smul_zero]
  · right
    intro w hwK
    obtain ⟨d, hd⟩ := hw ⟨w, hwK⟩
    have hd' : d • v.val = w := congrArg Subtype.val hd
    refine ⟨(d * c⁻¹) • v.val, ?_⟩
    rw [map_smul, ← hc', smul_smul, mul_assoc, inv_mul_cancel₀ c0, mul_one, hd']

/-- rank F² = rank F gives ker F ∩ im F = 0. -/
theorem ker_inf_image_of_square {F : Block} (sq : (F*F).rank = F.rank) :
    blockKer F ⊓ blockImage F = ⊥ := by
  have k := ker_mul_eq (N:=F) (M:=F) sq
  rw [eq_bot_iff]
  rintro v ⟨hv, ⟨u, rfl⟩⟩
  have hu : u ∈ blockKer (F*F) := by
    rw [LinearMap.mem_ker, mulVecLin_mul_apply]; exact hv
  rw [k] at hu
  exact (Submodule.mem_bot ℝ).mpr hu

/-- Pure algebra: B maps ker F into ker T, C preserves ker T, F preserves ker A. -/
theorem kernel_maps {F T A B C : Block} (rel : RadixRelations F T A B C) :
    (∀ v ∈ blockKer F, B.mulVecLin v ∈ blockKer T) ∧
    (∀ v ∈ blockKer T, C.mulVecLin v ∈ blockKer T) ∧
    (∀ v ∈ blockKer A, F.mulVecLin v ∈ blockKer A) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [LinearMap.mem_ker, ← mulVecLin_mul_apply, rel.t1, mulVecLin_mul_apply,
      LinearMap.mem_ker.mp hv, map_zero]
  · rw [LinearMap.mem_ker, ← mulVecLin_mul_apply, rel.t2, mulVecLin_mul_apply,
      LinearMap.mem_ker.mp hv, map_zero]
  · rw [LinearMap.mem_ker, ← mulVecLin_mul_apply, ← rel.f0, mulVecLin_mul_apply,
      LinearMap.mem_ker.mp hv, map_zero]

/-- Branch (i), subbranch rank(TA) = 3 of a strict exact-leading interpretation splits into
(a) L := ker T = ker A = ker F, with B L ⊆ L, C L ⊆ L, and B, C injective on L
    (so B, C act on the line L by nonzero scalars), and L ⊆ im T; or
(b) ker T = ker A ⊆ im F ∩ im T, and ker F ⊆ im T. -/
theorem strict_exact_branch_one_cases (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I)
    (fc : (leading I .f * leading I .d2).rank = 2) (ta : (leading I .t * leading I .d0).rank = 3) :
    let G := leading I
    blockKer (G .d0) = blockKer (G .t) ∧ blockKer (G .t) ≤ blockImage (G .t) ∧
    blockKer (G .f) ≤ blockImage (G .t) ∧
    ((blockKer (G .t) = blockKer (G .f) ∧
        (∀ v ∈ blockKer (G .t), (G .d1).mulVecLin v ∈ blockKer (G .t)) ∧
        (∀ v ∈ blockKer (G .t), (G .d2).mulVecLin v ∈ blockKer (G .t)) ∧
        blockKer (G .t) ⊓ blockKer (G .d1) = ⊥ ∧ blockKer (G .t) ⊓ blockKer (G .d2) = ⊥) ∨
     blockKer (G .t) ≤ blockImage (G .f)) := by
  intro G
  obtain ⟨ti, kAT, -, -, kTW, kFW, kB, kC⟩ :=
    strict_exact_branch_one_subspaces I h00 hw hs rel fc ta
  obtain ⟨ranks,_⟩ := strict_exact_rank_two I h00 hw hs rel
  change [(G .f).rank,(G .t).rank,(G .d0).rank,(G .d1).rank,(G .d2).rank] = _ at ranks
  simp only [List.cons.injEq,and_true] at ranks
  obtain ⟨rF,rT,rA,rB,rC⟩ := ranks
  have sq := strict_square_f_rank I hw h00 hs
  change 3 ≤ ((G .f)^2).rank at sq
  rw [pow_two] at sq
  have up := Matrix.rank_mul_le_left (G .f) (G .f)
  have sq' : (G .f * G .f).rank = (G .f).rank := by omega
  have disj := ker_inf_image_of_square sq'
  obtain ⟨mB, mC, mA⟩ := kernel_maps rel
  refine ⟨kAT, kTW, kFW, ?_⟩
  have fkT : Module.finrank ℝ (blockKer (G .t)) = 1 := by have := rank_add_ker (G .t); omega
  have fkF : Module.finrank ℝ (blockKer (G .f)) = 1 := by have := rank_add_ker (G .f); omega
  have invT : ∀ v ∈ blockKer (G .t), (G .f).mulVecLin v ∈ blockKer (G .t) := by
    intro v hv; rw [← kAT] at hv ⊢; exact mA v hv
  rcases line_dichotomy fkT invT with h | h
  · left
    have e : blockKer (G .t) = blockKer (G .f) :=
      Submodule.eq_of_le_of_finrank_eq h (fkT.trans fkF.symm)
    refine ⟨e, fun v hv => mB v (e ▸ hv), mC, ?_, ?_⟩
    · rw [eq_bot_iff]; rintro v ⟨hv, hb⟩
      have : v ∈ blockKer (G .f) ⊓ blockImage (G .f) := ⟨e ▸ hv, kB hb⟩
      rw [disj] at this; exact this
    · rw [eq_bot_iff]; rintro v ⟨hv, hc⟩
      have : v ∈ blockKer (G .f) ⊓ blockImage (G .f) := ⟨e ▸ hv, kC hc⟩
      rw [disj] at this; exact this
  · right; exact h

end
end LogicUnity.Lanes.OpusC16

#print axioms LogicUnity.Lanes.OpusC16.line_dichotomy
#print axioms LogicUnity.Lanes.OpusC16.ker_inf_image_of_square
#print axioms LogicUnity.Lanes.OpusC16.kernel_maps
#print axioms LogicUnity.Lanes.OpusC16.strict_exact_branch_one_cases
