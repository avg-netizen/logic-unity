import LogicUnity.Lanes.AstraA6.GapChoice

/-! A sufficient boundary for every positive restart of an empty width chart.
Only the anchor continuation is tested. Both shapes genuinely stop ChoiceStep. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode

variable {d n : ℕ}

namespace EscapeSite

/-- The two literal four-row forms, allowing translation of the active
rows when they are copied with their owner. -/
def FourSpine (t : EscapeSite d n) : Prop :=
  ∃ (s : EscapeSite d n) (k : ℕ), t.h = s.v+k ∧
    (t.activeRows = s.shiftedFiveSpine.map (mapRow (sh s.v k)) ∨
     t.activeRows = s.pureAnchorSpine.map (mapRow (sh s.v k)))

theorem FourSpine.unexposed {t : EscapeSite d n} (H : t.FourSpine) : ¬ Exposed t := by
  obtain ⟨s,k,_,h⟩ := H
  rintro ⟨g,u,_,rfl⟩
  rw [activeRows_push] at h
  rcases h with h|h <;>
    have e := congrArg (fun p : Pat => (p.reverse.take 3).map Prod.snd) h <;>
    cases g <;> simp [front,anchorOnlyBlock,templateBlocks,templateBlock,templateRows,
      shiftedFiveSpine,pureAnchorSpine,mapRow,escapeLink,escapeRollFive,escapeAnchor] at e

theorem pure_four (s : EscapeSite d n) : (s.advanceAnchor 3).FourSpine := by
  refine ⟨s,0,rfl,Or.inr ?_⟩
  have e : mapRow (sh s.v 0) = id := by
    have a : sh s.v 0 = id := by funext x; simp [sh]
    funext z
    simp [mapRow,a]
  rw [e,List.map_id]
  have p : (s.advanceAnchor 3).pre = s.pre ++ s.pureAnchorSpine := by
    simp [advanceAnchor,anchorPrefix,pureAnchorSpine,templateBlocks,templateBlock,
      templateRows,escapeAnchor,List.append_assoc,Nat.add_assoc]
  rw [activeRows,p]
  change (s.pre ++ s.pureAnchorSpine).drop (s.v-1) = _
  rw [show s.v-1=s.pre.length by have := s.size; omega,List.drop_left]

end EscapeSite

namespace WidthAnchorRun

theorem restart_rank_of_four (C : WidthAnchorRun d n) (B : EntriesBounded C.site.pre)
    (empty : C.tail=[]) (m : ℕ)
    (four : ∀ t : EscapeSite d n, EntriesBounded t.pre → t.FourSpine → FossilPacketMode.anchors.Ranked t) :
    ∃ a, HasRankRaw ((C.after (2^(m+1))).site.pattern []) a := by
  have pow : 2 ≤ (2:ℕ)^(m+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos m
    omega
  obtain ⟨W,bw,ew,eq,_,_,spine⟩ := C.empty_restart_shifted_spine B empty (2^(m+1)-2)
  rw [show 2^(m+1)-2+2=2^(m+1) by omega] at eq
  let u := (W.advance 1).site
  have zero : (W.advance 1).tail=[] := by
    change W.tail.map _=[]
    simp [ew]
  have eu : W.advance 1=emptyChart u := same_site_tail rfl zero
  have e : (C.after (2^(m+1))).site=gapThree.cap u := by
    rw [eq]
    exact congrArg (fun U : WidthAnchorRun d n=>U.advancedSite 0) eu
  rw [e]
  refine u.gap_cap_rank_of_spines (W.advanced_site_bound bw 1)
    u.activeShift_copy (.refl u) ?_ ?_
  · intro t bt ht
    obtain ⟨k,h,a⟩ := ht
    have active : u.activeRows = W.site.shiftedFiveSpine := by
      change (W.advance 1).site.pre.drop (W.site.v-1) = _
      rw [spine,show W.site.v-1=W.site.pre.length by have := W.site.size; omega,List.drop_left]
    rw [active] at a
    exact four t bt ⟨W.site,k,h,Or.inl a⟩
  · intro _ _ _ s bs _
    exact four _ (s.advanceAnchor_endBound 3 bs) s.pure_four

theorem empty_chart_rank_of_four (C : WidthAnchorRun d n) (B : EntriesBounded C.site.pre)
    (empty : C.tail=[])
    (four : ∀ t : EscapeSite d n, EntriesBounded t.pre → t.FourSpine → FossilPacketMode.anchors.Ranked t) :
    ∃ a, HasRankRaw (C.anchorSite.olderStemCut 0) a :=
  (C.empty_chart_rank_iff empty).mpr (fun m => C.restart_rank_of_four B empty m four)

end WidthAnchorRun
end LogicUnity.Lanes.AstraA6
