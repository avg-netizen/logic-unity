import LogicUnity.CrossRepo.DotRankD2OuterFirstClose
import LogicUnity.CrossRepo.DotRankD2OuterCloseRoute
import LogicUnity.CrossRepo.DotRankD2OuterPaddedPair

/-! The fourth first-receiver row is not another quiet two-aim
close. Its pair expansion moves the old close alias and inserts an
extra receiver mark. The native stage below is the exact routed
output, with the new virtual header made explicit. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.CrossRepo.DotRankMovingHeaderD2
open LogicUnity.Lanes.AstraA

def fourthPair : Pat := prefix19.take 13++[Stages.pair 12 13 14]
noncomputable def fourthClose : Pat := prefix19.take 13++[dotCloseAlias close5 (.up deck10Plus) 10 11 13]

theorem D2_fourth_pair : Raw.case (prefix19.take 14)=.M ∧
    M (prefix19.take 14)=some fourthPair := by
  have h:=padded_pair_read (X:=pair6) (o:=.up deck10Plus) (b:=12) (i:=13) (a:=14)
    (L:=[0,1,2,3,4,5]) (R:=[8,9,10,11,12,13])
    pre6Plus site10PlusReal (show prefix19.take 9<+:prefix19.take 13 by decide)
    (by decide) (by decide) (by decide)
    ⟨4,rfl,rfl⟩ ⟨5,rfl,rfl⟩
    (by exact valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  simpa only [fourthPair,show prefix19.take 13++[columns [0,1,2,3,4,5] [8,9,10,11,12,13] pair6.source [pair6.source+1] 14]=prefix19.take 14 by decide] using h

theorem D2_fourth_copy : Raw.case fourthPair=.M ∧ M fourthPair=some fourthClose := by
  change Raw.case fourthPair=.M ∧ M fourthPair=some
    (prefix19.take 13++[([0,1,2,3,4,5,6,8,9,10,11,13,14,15],7)])
  decide

theorem D2_fourth_route : Raw.case fourthClose=.M ∧
    M fourthClose=some (prefix19.take 13++Stages.block [10,11,12] 13 14 1 0) := by
  have v:Valid fourthClose:=valid_iff_syntax.mpr (by change _; decide)
  have s:Stable (prefix19.take 13):=stable_of_local (by decide)
  have route:PredRoute (prefix19.take 13) 13 [12] 11:=by
    change predecessor (prefix19.take 13) 13=12 ∧ predecessor (prefix19.take 13) 12=11
    decide
  have h:=dot_close_alias_route pre5Plus (b:=10) (i:=11) (a:=13)
    (by change 10≤10;decide) (by decide) (by decide)
    site10PlusReal (show prefix19.take 9<+:prefix19.take 13 by decide)
    (by decide) route (by decide) v s
  simpa only [fourthClose,show ([12]:Row).takeWhile (fun u=>decide (11 < u))=[12] by decide,
    show ([12]:Row).insertionSort (·≤·)=[12] by decide,List.length_singleton,List.cons_append,List.nil_append,show 13+1=14 by decide] using h

#print axioms D2_fourth_pair
#print axioms D2_fourth_copy
#print axioms D2_fourth_route
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2
