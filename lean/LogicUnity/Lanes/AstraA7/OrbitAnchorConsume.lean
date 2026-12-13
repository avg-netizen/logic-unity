import LogicUnity.Lanes.AstraA7.OrbitAnchoredLayer

/-! Consume the actual address-24 certificate in the
world that saved it. This uses the inductive Red
interpreter over the old mark, not a finite call
prefix or an assumed Fresh certificate. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawThreePairFirst
open LogicUnity.Lanes.AstraA

noncomputable def spineSite18 : Site := .up spineDeck18
def spineSegment18 : Pat := [spine25[17],spine25[18],spine25[19]]
def spineFrame18 : Pat := [spine25[20],spine25[21]]
def spineTail24 (n : ℕ) : Pat :=
  [spine25[22]]++([spine25[23],spine25[24]]++RawTransientClosure.copies 26 [stripe 26] n)

theorem spine_segment18_levels :
    Anchored.levels 1 spineSite18 [19] spineSegment18 := by
  have baseSeed : Anchored.levels 0 spineSite18 [] [spine25[17]] := ⟨rfl,spine_anchor18⟩
  exact ⟨by decide,by simp,_,_,rfl,by decide,baseSeed,Anchored.pair spineSite18 0 [] 19⟩

theorem spine_frame18_allows :
    Anchored.Allows (Anchored.levels 1) spineSite18 [19] 21 spineFrame18 :=
  Anchored.read_cap spineSite18 1 19 21 []

/-- The entire all-index stripe family is now
interpreted in the *preceding* marked world at
18, not merely admitted at its last face. -/
theorem spine_stripes_ready_at18 (n : ℕ) :
    Ready spineSite18 (spineSegment18++spineFrame18++spineTail24 n) := by
  have red : Red anchorMarked spineMark19 21 23 (spineTail24 n) :=
    reflect_red anchorMarked_per spineMark19 (spine_expanded_has_reflected_block n)
  have read := red _ Anchored.mark_rules
  exact read spineSegment18 spineFrame18 (by decide) (by decide) (by decide)
    spine_segment18_levels spine_frame18_allows

theorem spine_stripes_red_at14 (n : ℕ) :
    Red anchorMarked spineMark14 15 17
      ([spine25[16]]++(spineSegment18++spineFrame18++spineTail24 n)) := by
  have ready := spine_stripes_ready_at18 n
  have red : Red spineDeck18.M.world spineDeck18.x 15 17
      ([spine25[16]]++(spineSegment18++spineFrame18++spineTail24 n)) :=
    ready _ (by decide) (sampled_marked_node spineMark14 15 17)
  exact reflect_red anchorMarked_per spineMark14 red

#print axioms spine_segment18_levels
#print axioms spine_stripes_ready_at18
#print axioms spine_stripes_red_at14
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
