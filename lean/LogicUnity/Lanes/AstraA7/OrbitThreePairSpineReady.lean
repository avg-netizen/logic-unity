import LogicUnity.Lanes.AstraA7.OrbitAnchorConsume
import LogicUnity.Lanes.AstraA7.OrbitSealedWide

/-! Interpret the stripe family through the sealed
width-ten action. The inner proof works over every
receiving model with the same named coordinates, so
it can be used over the refined early capsule. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawThreePairFirst
open LogicUnity.Lanes.AstraA

noncomputable def start14 (m : Model) (x : Index) (hi : m.top x<9) : Mark :=
  ⟨.up ⟨m,x,9,12,13,hi,by decide,by decide⟩,14,by change 13<14;decide⟩

noncomputable def saved18 (x : Mark) (hi : x.aim<15) : Site :=
  .up ⟨sample anchorMarked_per x,[],15,17,18,hi,by decide,by decide⟩

noncomputable def start19 (x : Mark) (hi : x.aim<15) : Mark :=
  ⟨saved18 x hi,19,by change 18<19;decide⟩

noncomputable def saved24 (x : Mark) (hi : x.aim<21) : Deck :=
  ⟨sample anchorMarked_per x,[],21,23,24,hi,by decide,by decide⟩

theorem stripes_reflect_at19 (m : Model) (p : Index) (lo : m.top p<9) (n : ℕ) :
    Red anchorMarked (start19 (start14 m p lo) (by change 14<15;decide)) 21 23 (spineTail24 n) := by
  let x := start19 (start14 m p lo) (by change 14<15;decide)
  let d := saved24 x (by change 19<21;decide)
  let l : Level d.M.world := ⟨d.x,21,23,24,d.hh,d.hb,d.bc⟩
  have anchor : AnchorRich (.up d) [spine25[23]] :=
    anchor_rich_from_mark_face x (i:=21) (j:=23) (k:=24) (by change 19<21;decide) (by decide) (by decide)
  have step := (panel_group (show Persistent d.M.world from d.M.per) l n).get anchor.stem rfl
  have u : Block d.M.world d.x 21 23 [spine25[22]] := sampled_marked_node x 21 23
  have red := ((step.get u rfl).get d.hh d.hb).2
  change Red d.M.world d.x 21 23 ([spine25[22]]++([spine25[23]]++groupRows 21 23 24 n)) at red
  rw [stripeGroup_exact n,←List.append_assoc [spine25[23]]] at red
  exact reflect_red anchorMarked_per x red

theorem stripes_reflect_at14 (m : Model) (p : Index) (lo : m.top p<9) (n : ℕ) :
    Red anchorMarked (start14 m p lo) 15 17
      ([spine25[16]]++(spineSegment18++spineFrame18++spineTail24 n)) := by
  let x := start14 m p lo
  let y := start19 x (by change 14<15;decide)
  let l := y.site
  have anchor : AnchorRich l [spine25[17]] :=
    anchor_rich_from_mark_face x (i:=15) (j:=17) (k:=18) (by change 14<15;decide) (by decide) (by decide)
  have seed : Anchored.levels 0 l [] [spine25[17]] := ⟨rfl,anchor⟩
  have level : Anchored.levels 1 l [19] spineSegment18 :=
    ⟨by change 18<19;decide,by simp,_,_,rfl,by change 18+1=19;decide,seed,Anchored.pair l 0 [] 19⟩
  have T : Anchored.Allows (Anchored.levels 1) l [19] 21 spineFrame18 :=
    Anchored.read_cap l 1 19 21 []
  have ready := (stripes_reflect_at19 m p lo n _ Anchored.mark_rules) _ _ (by change 19<21;decide)
    (by change 18+3=21;decide) (by decide) level T
  have red : Red (sample anchorMarked_per x).world [] 15 17
      ([spine25[16]]++(spineSegment18++spineFrame18++spineTail24 n)) :=
    ready _ rfl (sampled_marked_node x 15 17)
  exact reflect_red anchorMarked_per x red

theorem all_stripes_ready_at_sealed13 (n : ℕ) :
    Ready (.up sealedDeck13) ((spine25.drop 12)++RawTransientClosure.copies 26 [stripe 26] n) := by
  let l : Site := .up sealedDeck13
  have seed : Anchored.levels 0 l [] [spine25[12]] := ⟨rfl,sealed_anchor13⟩
  have level : Anchored.levels 1 l [14] [spine25[12],capAfterAnchor] :=
    ⟨by decide,by simp,_,_,rfl,by decide,seed,sealed_wide_allows⟩
  have T : Anchored.Allows (Anchored.levels 1) l [14] 15 [spine25[14],spine25[15]] :=
    Anchored.read_cap l 1 14 15 []
  have red := stripes_reflect_at14 sealedDeck13.M sealedDeck13.x sealedDeck13.hh n
  have ret := (red _ Anchored.mark_rules) _ _ (by decide) (by decide) (by decide) level T
  exact ret

/-- The late stripe families have been consumed all
the way back to the original pre-spine capsule,
at the old source-9/receiver-12 cut, in the full
inductive Red interpretation. -/
theorem all_stripes_red_at_early_capsule (n : ℕ) :
    Red (sealed anchorMarked) earlySpineCapsule 9 12
      ((spine25.drop 11)++RawTransientClosure.copies 26 [stripe 26] n) := by
  have red := (all_stripes_ready_at_sealed13 n) _ (by decide) sealed_node12
  exact reflect_red (sealed_per anchorMarked_per) earlySpineCapsule red

#print axioms all_stripes_ready_at_sealed13
#print axioms all_stripes_red_at_early_capsule
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
