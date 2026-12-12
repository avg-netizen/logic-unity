import LogicUnity.Lanes.AstraA6.FourBoundary
import LogicUnity.Lanes.AstraA6.BOMinimalWholeArchive

/-! The common four-plus-three suffix of both routes from an empty
width chart. Its first four rows may resolve earlier forward references. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode
variable {d n : ℕ}

namespace EscapeSite

/-- The prefix need only be bounded by the end of its next four rows. -/
def FourBound (u : EscapeSite d n) : Prop :=
  ∀ r ∈ u.pre, ∀ x ∈ r.1, x ≤ u.v + 4

theorem fourBound_of_bound {u : EscapeSite d n} (b : EntriesBounded u.pre) :
    u.FourBound := by
  intro r hr x hx
  have h := b r hr x hx
  rw [u.size] at h
  omega

theorem four_bound_iff (u : EscapeSite d n) (five : Bool) :
    EntriesBounded (u.fourCap five).pre ↔ u.FourBound := by
  have size : (u.fourCap five).pre.length+1 = u.v+4 := by
    rw [fourCap_pre,List.length_append]
    have := u.size
    have w : (u.fourRows five).length=4 := by cases five <;> rfl
    omega
  constructor
  · intro h z hz x hx
    have a := h z (by rw [fourCap_pre]; exact List.mem_append_left _ hz) x hx
    rwa [size] at a
  · intro h z hz x hx
    rw [size]
    rw [fourCap_pre] at hz
    rcases List.mem_append.mp hz with a|a
    · exact h z a x hx
    have := u.dh
    have := u.hv
    cases five <;>
      simp [fourRows,pureAnchorSpine,shiftedFiveSpine] at a <;>
      rcases a with rfl|rfl|rfl|rfl <;>
      simp [escapeLink,escapeAnchor,escapeRollFive] at hx <;> omega

/-- Same mode for both fronts. The last three rows use the first
block's owner and its endpoint. -/
def seven (u : EscapeSite d n) (five : Bool) :=
  (fourMode five).cap (u.fourCap five)

theorem seven_shape (u : EscapeSite d n) (five : Bool) :
    (u.seven five).pre =
      u.pre ++ u.fourRows five ++ (fourMode five).front d u.v (u.v+4) ∧
    (u.seven five).h = u.v+4 ∧ (u.seven five).v = u.v+7 ∧
    (u.FourBound → EntriesBounded (u.seven five).pre) := by
  have eq : (u.fourCap five).v = u.v+4 := by cases five <;> rfl
  unfold seven
  refine ⟨?_,by rw [cap_h,eq],by rw [cap_v,eq],?_⟩
  · rw [cap_pre,fourCap_pre,fourCap_h,eq]
  · exact fun h => (fourMode five).push_bound _ ((u.four_bound_iff five).mpr h)

/-- All nonminimal choices produce the pure seven-row shape, even
if the incoming template is itself a shifted restart. -/
theorem side_iff_seven (s : EscapeSite d n) :
    gapThree.SideRanks s ↔
      ∀ j : ℕ, anchors.Ranked ((s.beforeLastThree (2^(j+2)-4)).seven false) :=
  forall_congr' (fun j => s.nonminimal_rank_iff_cap j)

end EscapeSite

namespace WidthAnchorRun

theorem anchor_bound_iff (C : WidthAnchorRun d n) (empty : C.tail=[]) :
    EntriesBounded C.anchorSite.pre ↔ C.site.FourBound := by
  have e : C = emptyChart C.site := same_site_tail rfl empty
  have eq : C.anchorSite.pre = (C.site.fourCap true).pre := by
    conv_lhs => rw [e]
    rfl
  rw [eq,C.site.four_bound_iff]

private theorem advance_weak (C : WidthAnchorRun d n) (k : ℕ) (b : C.site.FourBound) :
    (C.advance k).site.FourBound := by
  intro r hr x hx
  change x ≤ C.cut+k+4
  change r∈C.site.pre ++ (C.site.widthAnchorBody C.tail ++ C.anchors k) at hr
  have le : C.site.v ≤ C.cut := by unfold cut; omega
  rcases List.mem_append.mp hr with old|new
  · have := b r old x hx
    omega
  have hv := C.site.hv
  rcases List.mem_append.mp new with first|last
  · have h := C.legal r first x hx
    change x ≤ C.site.h ∨ C.site.v ≤ x ∧ x ≤ C.cut at h
    omega
  · have h := templateBlocks_bound hv le (show TemplateFits 1 [] from trivial) k r last x hx
    simp only [List.length_nil,zero_add,Nat.one_mul] at h
    omega

theorem after_fourBound (C : WidthAnchorRun d n) (k : ℕ) (b : C.site.FourBound) :
    (C.after k).site.FourBound := by
  induction k generalizing C with
  | zero => exact b
  | succ k ih => exact ih (C.advance k) (C.advance_weak k b)

/-- Strip the last two width rolls. No end bound on the chart before
those rolls is used. -/
theorem restart_seven (C : WidthAnchorRun d n) (empty : C.tail=[]) (k : ℕ) :
    ∃ u : EscapeSite d n, (C.after (k+2)).site = u.seven true ∧
      (C.site.FourBound → u.FourBound) := by
  induction k generalizing C with
  | zero =>
    refine ⟨C.site,?_,fun h=>h⟩
    have e : C = emptyChart C.site := same_site_tail rfl empty
    conv_lhs => rw [e]
    rfl
  | succ k ih =>
    obtain ⟨u,e,h⟩ := ih (C.advance (k+2)) (by change C.tail.map _=[]; simp [empty])
    exact ⟨u,e,fun b=>h (C.advance_weak (k+2) b)⟩

end WidthAnchorRun
end LogicUnity.Lanes.AstraA6
