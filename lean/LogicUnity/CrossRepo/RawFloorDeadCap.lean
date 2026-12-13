import LogicUnity.CrossRepo.RawAffineTransient

/-! A literal pair whose cap is not transient. The pattern below satisfies the
floor grammar (two sibling entries under one link). Its pair is transient and
its child ends in a seven-entry cap, but that cap cannot copy: the copied
interval mentions the name 5, strictly between the two moved names 4 and 6.
So the raw case of the cap pattern is deletion, and its only raw child is the
frame without the cap. Found by an external finite-model check (Gemini memo of
2026-12-13) and confirmed here by evaluation. Whether the pattern occurs below
`Floor.F` is not decided. -/
namespace LogicUnity.CrossRepo.RawFloorDeadCap

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.RawCallOrder

def book : Pat := base++[([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,6,7],1),
  ([3,4,5,7,8],2),([3,4,6,8,9],2)]

def capped : Pat := book++[([3,4,6,8,9,10],3),([3,4,6,8,9,10,11],3)]

set_option maxRecDepth 100000 in
example : Raw.case (book++[([6,8,9,10],1)])=.M := by decide

set_option maxRecDepth 100000 in
example : M (book++[([6,8,9,10],1)])=some capped := by decide

set_option maxRecDepth 100000 in
theorem capped_del : Raw.case capped=.del := by decide

set_option maxRecDepth 100000 in
theorem capped_step : rawStep capped 0=some capped.dropLast := by decide

end LogicUnity.CrossRepo.RawFloorDeadCap

#print axioms LogicUnity.CrossRepo.RawFloorDeadCap.capped_del
#print axioms LogicUnity.CrossRepo.RawFloorDeadCap.capped_step
