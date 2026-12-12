import LogicUnity.Lanes.AstraA6.BOMinimalMixedEmptyChart
import LogicUnity.Lanes.AstraA6.OlderWidthArchiveTransfer

/-! The restart after emptying the whole tape has a different
local geometry: the final roll leaves gap three, not the
gap-one anchor condition used to start the tape. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

theorem WidthAnchorRun.after_succ_site_gap {d n : ℕ} (C : WidthAnchorRun d n) (j : ℕ) :
    (C.after (j+1)).site.v=(C.after (j+1)).site.h+C.tail.length+3 := by
  induction j generalizing C with
  | zero=>
    change C.cut+0=C.site.v+C.tail.length+3
    simp [WidthAnchorRun.cut]
  | succ j ih=>
    change ((C.advance (j+1)).after (j+1)).site.v=
      ((C.advance (j+1)).after (j+1)).site.h+C.tail.length+3
    rw [ih]
    change _ + (C.tail.map _).length + 3 = _
    rw [List.length_map]

theorem EscapeSite.gapThree_not_finalWidthAnchor {d n : ℕ} (s : EscapeSite d n)
    (gap : s.v=s.h+3) : ¬s.FinalWidthAnchor := by
  intro h
  have e := EscapeSite.FinalWidthAnchor.v_succ h
  omega

theorem WidthAnchorRun.empty_chart_gap_three {d n : ℕ} (C : WidthAnchorRun d n)
    (empty : C.tail=[]) (m : ℕ) :
    let D := C.after (2^(m+1))
    D.site.v=D.site.h+3 ∧ ¬D.site.FinalWidthAnchor ∧
      (E (C.anchorSite.olderStemCut 0) (m+1)).bind (moves (2^(m+1)+(n+1)))=
        some (D.site.pattern []) := by
  let D := C.after (2^(m+1))
  have pp : 0<(2:ℕ)^(m+1) := by positivity
  obtain ⟨j,e⟩ : ∃ j : ℕ, 2^(m+1)=j+1 := ⟨2^(m+1)-1,by omega⟩
  have gap : D.site.v=D.site.h+3 := by
    change (C.after (2^(m+1))).site.v=(C.after (2^(m+1))).site.h+3
    rw [e,C.after_succ_site_gap,empty]
    simp
  exact ⟨gap,D.site.gapThree_not_finalWidthAnchor gap,C.empty_chart_child empty m⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.empty_chart_gap_three
