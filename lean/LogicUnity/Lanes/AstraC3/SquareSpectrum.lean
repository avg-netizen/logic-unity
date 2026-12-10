import LogicUnity.Lanes.AstraC3.SquareF
import LogicUnity.Lanes.AstraC3.EqualBinaryRanks
import LogicUnity.Lanes.AstraC3.Residual
import LogicUnity.Lanes.AstraC3.ZeroMultiplicity

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

theorem strict_compressed_f_rank (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) : 3 ≤ (componentDigit I .f).rank := by
  by_cases h : (leading I .f).det = 0
  · exact rank_ge_three_of_square (rank_three_of_singular h (strict_rank_ge_three I hw h00 hs (s:=.f) trivial))
      (strict_square_f_rank I hw h00 hs) (componentDigit_charpoly I (a:=.f) trivial)
  · have c := (component_det I (a:=.f) trivial).trans_ne h
    have rk := (componentDigit I .f).rank_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr c))
    simp [rk]

theorem no_strict_of_c_regular_t_singular (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) (hc : (leading I .d2).det ≠ 0) (ht : (leading I .t).det = 0) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  let G := componentDigit I
  have rel := radix_components I hw
  have rev : RadixRelations (G .t) (G .f) (G .d2) (G .d1) (G .d0) :=
    ⟨rel.t2,rel.t1,rel.t0,rel.f2,rel.f1,rel.f0⟩
  have ⟨step,_,_,_,_,_⟩ := image_invariant rev ((component_det I (a:=.d2) trivial).trans_ne hc) (U:=⊤)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
  have sub : blockImage (G .f) ≤ blockImage (G .t) := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨w,_,e⟩ := step v Submodule.mem_top
    exact ⟨w,e⟩
  have le : (G .f).rank ≤ (G .t).rank := Submodule.finrank_mono sub
  have rf : 3 ≤ (G .f).rank := strict_compressed_f_rank I h00 hw hs
  have rt : (G .t).rank = 3 := rank_three_of_singular ((component_det I (a:=.t) trivial).trans ht) (rf.trans le)
  exact no_strict_of_endpoint_equal_ranks I hw h00 (Or.inr hc) (by change (G .f).rank = (G .t).rank;omega) r hs

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.strict_compressed_f_rank
#print axioms LogicUnity.Lanes.AstraC3.no_strict_of_c_regular_t_singular
