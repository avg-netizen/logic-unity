import LogicUnity.Lanes.AstraA7.OrbitReflectedSpine
import LogicUnity.Lanes.AstraA7.OrbitSealedRead
import LogicUnity.CrossRepo.RawThreePairCapsuleControl

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawStableFrontier RawCallOrder RawTransientClosure RawThreePairFirst
open LogicUnity.Lanes.AstraA

theorem alternate_site13_real : Site.real (.up spineDeck13) (capHistoryAlt.take 12) := by
  have mark : AnchorMark.real spineMark3 (capHistoryAlt.take 11) :=
    ⟨firstRow,[Stages.pair 0 1 2],trivial,rfl,rfl,(seed .start).anchor,by decide⟩
  exact ⟨_,[rowNode .start 9 12],mark,by decide,by decide,
    sampled_marked_node spineMark3 9 12,by decide⟩

theorem alternate_mark14_real : AnchorMark.real spineMark14 capHistoryAlt :=
  ⟨capHistoryAlt.take 12,[spine25[12]],alternate_site13_real,by decide,by decide,spine_anchor13,by decide⟩

theorem actual_mark14_real_at_cut : AnchorMark.real spineMark14 capHistory :=
  ⟨spine25.take 12,[spine25[12]],spine_site13_real,by decide,by decide,spine_anchor13,by decide⟩

noncomputable def spineCapsule : Capsule anchorMarked :=
  ⟨spineMark14,3,exactCapsule,by decide,by decide⟩

/-- Both histories are genuinely realized by the
unsealed *same* world at mark 14. They write
different suffixes from the actual ten-entry face.
The sealed world and its own sample distinguish
them while keeping the ambient mark unchanged. -/
theorem reflected_mark_needs_its_earlier_capsule :
    AnchorMark.real spineMark14 capHistory ∧ AnchorMark.real spineMark14 capHistoryAlt ∧
    Option.map (List.drop 13) (M (capHistory++[capAfterAnchor])) ≠
      Option.map (List.drop 13) (M (capHistoryAlt++[capAfterAnchor])) ∧
    (sample (sealed_per anchorMarked_per) spineCapsule).world.real [] capHistory ∧
    ¬(sample (sealed_per anchorMarked_per) spineCapsule).world.real [] capHistoryAlt := by
  refine ⟨actual_mark14_real_at_cut,alternate_mark14_real,by decide,?_,?_⟩
  · exact ⟨actual_mark14_real_at_cut,spine25.take 2,(spine25.take 13).drop 5,by decide,by decide⟩
  intro unsealed
  have test := sampled_capsule_read anchorMarked_per spineCapsule [] unsealed
    (r:=capAfterAnchor) (by decide) (by decide)
  have impossible : altCapsule=exactCapsule := by
    change spanRows capHistoryAlt capAfterAnchor=exactCapsule at test
    exact test
  exact (by decide : altCapsule≠exactCapsule) impossible

#print axioms reflected_mark_needs_its_earlier_capsule
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
