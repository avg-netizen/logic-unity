import LogicUnity.Lanes.AstraA8.HistorySeamFrontier
import LogicUnity.Lanes.AstraA8.HistoryDemandedAccessExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.DemandedExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide SeamExample

/-- Old root 4 has a genuine threshold, not an all-or-nothing
archive verdict. Omitting its only usable cutoff leaves no match. -/
theorem safe_cut_control :
    safeCut left right (fun _=>true) id 4=some 3 ∧
    safeCut left right (fun x=>x != 3) id 4=none ∧
    safeCut left right (fun _=>true) id 3=some 0 ∧
    firstOld left.length (gapHi liveRow) (names (left++liveBody) liveRow).reverse=some (4,[]) ∧
    gapLo liveRow=3 := by decide

#print axioms safe_cut_control
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.DemandedExample
