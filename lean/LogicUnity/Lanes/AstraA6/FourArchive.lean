import LogicUnity.Lanes.AstraA6.SpineBoundary

/-! Transport the four-row boundary through the original width chart
and its whole mixed archive, including all pair-link returns. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

variable {d n : ℕ}

theorem MixedArchiveState.rank_of_four (X : MixedArchiveState d n) (p : X.Proper)
    (B : EntriesBounded X.base.site.pre) (empty : X.base.tail=[])
    (four : ∀ t : EscapeSite d n, EntriesBounded t.pre → t.FourSpine →
      FossilPacketMode.anchors.Ranked t) : X.Ranked := by
  have after (C : WidthAnchorRun d n) (k : ℕ) (b : EntriesBounded C.site.pre) :
      EntriesBounded (C.after k).site.pre := by
    induction k generalizing C with
    | zero => exact b
    | succ k ih => exact ih (C.advance k) (C.advanced_site_bound b k)
  apply (X.ranked_iff_reachable_empty_of_invariant p
    (I:=fun s=>EntriesBounded s.pre) B after).mpr
  intro Y reach done bound
  have len := reach.base_orbit.tail_length
  rw [empty,List.length_nil] at len
  rw [MixedArchiveState.Ranked,Y.empty_pattern done]
  exact Y.base.empty_chart_rank_of_four bound (List.length_eq_zero_iff.mp len) four

namespace WidthAnchorRun

theorem pairLink_rank_of_four (C : WidthAnchorRun d n) (B : EntriesBounded C.site.pre)
    (empty : C.tail=[])
    (four : ∀ t : EscapeSite d n, EntriesBounded t.pre → t.FourSpine →
      FossilPacketMode.anchors.Ranked t) (r : ℕ) :
    ∃ a, HasRankRaw (C.anchorSite.pairLinkCut r) a := by
  apply (C.anchorSite.pairLink_rank_iff_older_returns r).mpr
  intro p hp
  obtain ⟨w,k,_,eq⟩ := C.anchorSite.pairLinkReturns_word r hp
  rw [eq]
  exact (MixedArchiveState.mk C ⟨[],⟨w,k⟩⟩).rank_of_four
    (by simp [MixedArchiveState.Proper]) B empty four

theorem anchor_rank_of_four (C : WidthAnchorRun d n) (B : EntriesBounded C.site.pre)
    (empty : C.tail=[])
    (four : ∀ t : EscapeSite d n, EntriesBounded t.pre → t.FourSpine →
      FossilPacketMode.anchors.Ranked t) :
    FossilPacketMode.anchors.Ranked C.anchorSite := by
  classical
  have H (j : ℕ) : ∃ a, HasRankRaw ((C.anchorSite.advanceAnchor 1).linkReturn (j+1)) a := by
    rw [C.anchorSite.advanceAnchor_one_linkReturn]
    exact C.pairLink_rank_of_four B empty four _
  choose f h using H
  exact ⟨_,(C.anchorSite.advanceAnchor 1).linkReturn_rank.mpr ⟨f,h,rfl⟩⟩

end WidthAnchorRun
end LogicUnity.Lanes.AstraA6
