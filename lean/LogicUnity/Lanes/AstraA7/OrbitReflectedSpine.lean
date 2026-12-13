import LogicUnity.Lanes.AstraA7.OrbitReflectedAnchor
import LogicUnity.CrossRepo.RawThreePairRelay

/-! Materialize the reflected worlds at the actual
three-pair spine. The eight-entry faces at 13, 18
and 24 are each the first row of the next marked
history; none is replaced by a four-entry seed. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawThreePairFirst
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA

def spineMark3 : Mark := ⟨.start,3,by decide⟩
noncomputable def spineDeck13 : Deck := ⟨sample anchorMarked_per spineMark3,[],9,12,13,
  by change 3 < 9;decide,by decide,by decide⟩
noncomputable def spineMark14 : Mark := ⟨.up spineDeck13,14,by change 13 < 14;decide⟩
noncomputable def spineDeck18 : Deck := ⟨sample anchorMarked_per spineMark14,[],15,17,18,
  by change 14 < 15;decide,by decide,by decide⟩
noncomputable def spineMark19 : Mark := ⟨.up spineDeck18,19,by change 18 < 19;decide⟩
noncomputable def spineDeck24 : Deck := ⟨sample anchorMarked_per spineMark19,[],21,23,24,
  by change 19 < 21;decide,by decide,by decide⟩
noncomputable def spineMark25 : Mark := ⟨.up spineDeck24,25,by change 24 < 25;decide⟩

theorem sampled_marked_node (x : Mark) (i j : ℕ) :
    Block (sample anchorMarked_per x).world [] i j [rowNode x.site i j] :=
  ((anchor_mark_view x).trans (visit_view anchorMarked_per x [])).block (site_node x.site i j)

theorem spine_mark3_real : AnchorMark.real spineMark3 (spine25.take 11) :=
  ⟨firstRow,[Stages.pair 0 1 2],trivial,rfl,rfl,(seed .start).anchor,by decide⟩

theorem spine_anchor13 : AnchorRich (.up spineDeck13) [spine25[12]] :=
  anchor_rich_from_mark_face spineMark3 (i:=9) (j:=12) (k:=13)
    (by change 3 < 9;decide) (by decide) (by decide)

theorem spine_site13_real : Site.real (.up spineDeck13) (spine25.take 12) := by
  refine ⟨spine25.take 11,[rowNode .start 9 12],spine_mark3_real,by decide,by decide,
    sampled_marked_node spineMark3 9 12,by decide⟩

theorem spine_mark14_real : AnchorMark.real spineMark14 (spine25.take 16) :=
  ⟨spine25.take 12,[spine25[12]],spine_site13_real,by decide,by decide,spine_anchor13,by decide⟩

theorem spine_anchor18 : AnchorRich (.up spineDeck18) [spine25[17]] :=
  anchor_rich_from_mark_face spineMark14 (i:=15) (j:=17) (k:=18)
    (by change 14 < 15;decide) (by decide) (by decide)

theorem spine_site18_real : Site.real (.up spineDeck18) (spine25.take 17) := by
  refine ⟨spine25.take 16,[rowNode (.up spineDeck13) 15 17],spine_mark14_real,
    by decide,by decide,sampled_marked_node spineMark14 15 17,?_⟩
  change spine25.take 16++[([9,12,13,15,17,18],3)]<+:spine25.take 17
  decide

theorem spine_mark19_real : AnchorMark.real spineMark19 (spine25.take 22) :=
  ⟨spine25.take 17,[spine25[17]],spine_site18_real,by decide,by decide,spine_anchor18,by decide⟩

theorem spine_anchor24 : AnchorRich (.up spineDeck24) [spine25[23]] :=
  anchor_rich_from_mark_face spineMark19 (i:=21) (j:=23) (k:=24)
    (by change 19 < 21;decide) (by decide) (by decide)

theorem spine_site24_real : Site.real (.up spineDeck24) (spine25.take 23) := by
  refine ⟨spine25.take 22,[rowNode (.up spineDeck18) 21 23],spine_mark19_real,
    by decide,by decide,sampled_marked_node spineMark19 21 23,?_⟩
  change spine25.take 22++[([15,17,18,21,23,24],3)]<+:spine25.take 23
  decide

theorem spine_mark25_real : AnchorMark.real spineMark25 spine25 :=
  ⟨spine25.take 23,[spine25[23]],spine_site24_real,by decide,by decide,spine_anchor24,by decide⟩

/-- All three actual prefixes realize their saved
face worlds simultaneously. This supplies the
archive at address 24 needed after the relay,
without asserting that every later read ranks. -/
theorem actual_three_nested_reflected_faces :
    AnchorMark.real spineMark14 (spine25.take 16) ∧
    AnchorMark.real spineMark19 (spine25.take 22) ∧
    AnchorMark.real spineMark25 spine25 :=
  ⟨spine_mark14_real,spine_mark19_real,spine_mark25_real⟩

open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7)
theorem actual_face24_root_pair_reopens :
    M (spine25++[w4 24 25 26])=some (spine25++[w6 21 23 24 25 26,w7 21 23 24 25]) := by
  have v : Valid ((spine25.take 23++[spine25[23]])++[w5 21 23 24 25]++[w4 24 25 26]) :=
    valid_iff_syntax.mpr (by decide)
  have s : Stable ((spine25.take 23++[spine25[23]])++[w5 21 23 24 25]) := stable_of_local (by decide)
  have run := anchor_pair_M (V:=spine25.take 23) (i:=25) spine_anchor24
    (by decide) (by decide) (by decide) v s
  change M ((spine25.take 23++[spine25[23]])++[w5 21 23 24 25]++[w4 24 25 26])=
    some (AstraA9.frame (spine25.take 23++[spine25[23]]) 21 23 24 25++[w7 21 23 24 25]) at run
  have e : (spine25.take 23++[spine25[23]])++[w5 21 23 24 25]=spine25 := by decide
  have o : AstraA9.frame (spine25.take 23++[spine25[23]]) 21 23 24 25=
    spine25++[w6 21 23 24 25 26] := by decide
  rw [e,o,List.append_assoc spine25 [w6 21 23 24 25 26] [w7 21 23 24 25]] at run
  exact run

#print axioms actual_three_nested_reflected_faces
#print axioms actual_face24_root_pair_reopens
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
