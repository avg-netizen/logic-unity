import LogicUnity.Lanes.AstraC3.Result

namespace LogicUnity.Lanes.OpusC13
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix
noncomputable section

theorem image_mul_left_eq {P M N : Block} (eq : blockImage M = blockImage N) :
    blockImage (P*M) = blockImage (P*N) := by
  simp only [blockImage,Matrix.mulVecLin_mul,LinearMap.range_comp] at eq ⊢
  rw [eq]

/-- If F² has the rank of F, then rank(TB) = rank(CF) ≤ rank(FC) = rank(BF).
Proof: CF = CF² (images of F and F² agree) and CF² = TBF, whose rank is at most rank(BF). -/
theorem cross_rank_le {F T A B C : Block} (rel : RadixRelations F T A B C)
    (sq : (F*F).rank = F.rank) : (T*B).rank ≤ (F*C).rank := by
  have im : blockImage (F*F) = blockImage F := product_image_of_rank sq
  have e : (C*(F*F)).rank = (C*F).rank :=
    congrArg (fun U : Submodule ℝ V4 => Module.finrank ℝ U) (image_mul_left_eq (P:=C) im)
  have w : C*(F*F) = T*B*F := by rw [← Matrix.mul_assoc, ← rel.t1]
  have le : (T*B*F).rank ≤ (B*F).rank := by
    rw [Matrix.mul_assoc]; exact Matrix.rank_mul_le_right _ _
  rw [rel.t1, ← e, w, rel.f2]
  exact le

/-- In the exact-leading residual branch rank(FC) = 2, also rank(TB) = rank(CF) = 2. -/
theorem strict_exact_fc_branch (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I)
    (fc : (leading I .f * leading I .d2).rank = 2) :
    (leading I .t * leading I .d1).rank = 2 ∧ (leading I .d2 * leading I .f).rank = 2 := by
  obtain ⟨ranks,_⟩ := strict_exact_rank_two I h00 hw hs rel
  let G := leading I
  change [(G .f).rank,(G .t).rank,(G .d0).rank,(G .d1).rank,(G .d2).rank] = _ at ranks
  simp only [List.cons.injEq,and_true] at ranks
  have sq := strict_square_f_rank I hw h00 hs
  change 3 ≤ ((G .f)^2).rank at sq
  rw [pow_two] at sq
  have up := Matrix.rank_mul_le_left (G .f) (G .f)
  have sq' : (G .f * G .f).rank = (G .f).rank := by omega
  have le := cross_rank_le rel sq'
  change (G .t * G .d1).rank ≤ (G .f * G .d2).rank at le
  have lo : 2 ≤ (G .t * G .d1).rank := product_rank_two ranks.2.1 ranks.2.2.2.1
  have tb : (G .t * G .d1).rank = 2 := by change (G .f * G .d2).rank = 2 at fc; omega
  exact ⟨tb, rel.t1 ▸ tb⟩

/-- Subbranch rank(FC) = 2, rank(TA) = 3: then im T = im B, so rank(T²) = rank(TB) = 2,
i.e. ker T ⊆ im T. -/
theorem strict_exact_fc_ta_branch (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I)
    (fc : (leading I .f * leading I .d2).rank = 2) (ta : (leading I .t * leading I .d0).rank = 3) :
    (leading I .t * leading I .t).rank = 2 := by
  obtain ⟨ranks,_⟩ := strict_exact_rank_two I h00 hw hs rel
  let G := leading I
  change [(G .f).rank,(G .t).rank,(G .d0).rank,(G .d1).rank,(G .d2).rank] = _ at ranks
  simp only [List.cons.injEq,and_true] at ranks
  have tb := (strict_exact_fc_branch I h00 hw hs rel fc).1
  change (G .t * G .d1).rank = 2 at tb
  change (G .t * G .d0).rank = 3 at ta
  have bt : (G .d1 * G .t).rank = 3 := rel.t0 ▸ ta
  have ti : blockImage (G .t) = blockImage (G .d1) :=
    (product_image_of_rank (ta.trans ranks.2.1.symm)).symm.trans
      ((congrArg blockImage rel.t0).trans (product_image_of_rank (bt.trans ranks.2.2.2.1.symm)))
  have e : (G .t * G .t).rank = (G .t * G .d1).rank :=
    congrArg (fun U : Submodule ℝ V4 => Module.finrank ℝ U) (image_mul_left_eq (P:=G .t) ti)
  change (G .t * G .t).rank = 2
  omega

/-- Branch rank(TA) = 2 with rank(T²) = 3: by the reversed cross-rank inequality,
rank(FB) = rank(AT) = 2. -/
theorem strict_exact_ta_branch (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I)
    (ta : (leading I .t * leading I .d0).rank = 2) (tt : (leading I .t * leading I .t).rank = 3) :
    (leading I .f * leading I .d1).rank = 2 ∧ (leading I .d0 * leading I .t).rank = 2 := by
  obtain ⟨ranks,_⟩ := strict_exact_rank_two I h00 hw hs rel
  let G := leading I
  change [(G .f).rank,(G .t).rank,(G .d0).rank,(G .d1).rank,(G .d2).rank] = _ at ranks
  simp only [List.cons.injEq,and_true] at ranks
  have rev : RadixRelations (G .t) (G .f) (G .d2) (G .d1) (G .d0) :=
    ⟨rel.t2,rel.t1,rel.t0,rel.f2,rel.f1,rel.f0⟩
  change (G .t * G .t).rank = 3 at tt
  change (G .t * G .d0).rank = 2 at ta
  have le := cross_rank_le rev (tt.trans ranks.2.1.symm)
  have lo : 2 ≤ (G .f * G .d1).rank := product_rank_two ranks.1 ranks.2.2.2.1
  have fb : (G .f * G .d1).rank = 2 := by omega
  exact ⟨fb, rel.f1 ▸ fb⟩

/-- Refined exact-leading residual: a strict exact-leading interpretation has signature
33333 and lies in one of two branches
* rank(FC) = rank(TB) = rank(CF) = 2, and rank(T²) = 2 whenever rank(TA) = 3;
* rank(TA) = 2, and rank(FB) = rank(AT) = 2 whenever rank(T²) = 3. -/
theorem strict_exact_refined (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I) :
    let G := leading I
    digitRanks I = [3,3,3,3,3] ∧
    (((G .f * G .d2).rank = 2 ∧ (G .t * G .d1).rank = 2 ∧ (G .d2 * G .f).rank = 2 ∧
        ((G .t * G .d0).rank = 3 → (G .t * G .t).rank = 2)) ∨
     ((G .t * G .d0).rank = 2 ∧
        ((G .t * G .t).rank = 3 → (G .f * G .d1).rank = 2 ∧ (G .d0 * G .t).rank = 2))) := by
  obtain ⟨ranks,fc|ta⟩ := strict_exact_rank_two I h00 hw hs rel
  · obtain ⟨tb,cf⟩ := strict_exact_fc_branch I h00 hw hs rel fc
    exact ⟨ranks, Or.inl ⟨fc,tb,cf,fun ta => strict_exact_fc_ta_branch I h00 hw hs rel fc ta⟩⟩
  · exact ⟨ranks, Or.inr ⟨ta,fun tt => strict_exact_ta_branch I h00 hw hs rel ta tt⟩⟩

end
end LogicUnity.Lanes.OpusC13

#print axioms LogicUnity.Lanes.OpusC13.cross_rank_le
#print axioms LogicUnity.Lanes.OpusC13.strict_exact_fc_branch
#print axioms LogicUnity.Lanes.OpusC13.strict_exact_fc_ta_branch
#print axioms LogicUnity.Lanes.OpusC13.strict_exact_ta_branch
#print axioms LogicUnity.Lanes.OpusC13.strict_exact_refined
