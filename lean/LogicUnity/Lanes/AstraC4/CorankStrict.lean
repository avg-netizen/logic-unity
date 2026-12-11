import LogicUnity.Lanes.AstraC4.CorankBalance
import LogicUnity.Lanes.OpusC13.CrossRank

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

noncomputable section

/-- A strict exact-leading dimension-four interpretation must lose rank in both
mixed products, strengthening the earlier disjunction. -/
theorem strict_exact_common_rank_two (I : MatrixInterp 4)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) (hw : I.WeaklyOrients)
    {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I) :
    digitRanks I = [3,3,3,3,3] ∧
      (leading I .f * leading I .d2).rank = 2 ∧
      (leading I .t * leading I .d0).rank = 2 := by
  obtain ⟨ranks,drop⟩ := strict_exact_rank_two I h00 hw hs rel
  refine ⟨ranks,?_⟩
  change [(leading I .f).rank,(leading I .t).rank,(leading I .d0).rank,
    (leading I .d1).rank,(leading I .d2).rank] = _ at ranks
  simp only [List.cons.injEq,and_true] at ranks
  have sq := strict_square_f_rank I hw h00 hs
  rw [pow_two] at sq
  have up := Matrix.rank_mul_le_left (leading I .f) (leading I .f)
  have ff : (leading I .f * leading I .f).rank = 3 := by omega
  have eq := mixed_rank_balance rel ranks.1 ranks.2.1 ranks.2.2.1
    ranks.2.2.2.1 ranks.2.2.2.2 ff
  rcases drop with fc | ta
  · exact ⟨fc,eq.symm.trans fc⟩
  · exact ⟨eq.trans ta,ta⟩

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.strict_exact_common_rank_two
