import LogicUnity.Lanes.AstraA6.BOGapThreeOlderBase
import LogicUnity.Lanes.AstraA6.OlderAnchoredBO

/-! Nonminimal anchor exits preserve the strictly earlier owner
of their two-anchor cap, even across all mixed and stem copies. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem anchorCapOwner_controlledCopyInvariant {d n : ℕ} (k a : ℕ) :
    ControlledCopyInvariant (fun s : EscapeSite d n=>s.AnchorCapOwner k a) := by
  intro s cap _ T _ st bd m
  exact s.replicate_anchor_cap_owner_tail cap T st bd m

theorem EscapeSite.positive_afterAnchor_two_cap_owner {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (k : ℕ) :
    ∃ (t : EscapeSite d n) (a : ℕ), EntriesBounded t.pre ∧ t.AnchorCapOwner 2 a ∧
      s.afterAnchor (2^(k+2)-1)=t.advanceAnchor 1 := by
  obtain ⟨t,bt,⟨u,bu,e⟩,E⟩ := s.positive_afterAnchor_two_capped B k
  exact ⟨t,u.h,bt,⟨u,bu,rfl,e⟩,E⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.anchorCapOwner_controlledCopyInvariant
