import LogicUnity.Lanes.AstraA8.HistoryStraddlingCopy
import LogicUnity.Lanes.AstraA8.HistoryInsertedSpanExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₆)
open Worlds.CleanMatchedDebtExample (tag)
set_option maxHeartbeats 1000000

/-- One native coordinate, 12, has two literal roles at a
straddle. It maps to 13 as the previous row's successor
marker, but to 14 as the next native copied owner, since
the copy of the inserted row now occupies 13. -/
theorem actual_straddle_uses_two_placements :
    let H := P₆
    let K := insertedMiddle
    let f := insertShift H K
    let q := mapRow f tag
    let W := K++lateRows.map (mapRow f)
    copied (W++[q])=some (W++[nodeRow 5 11,nodeRow 9 12,nodeRow 0 13,nodeRow 0 14]) ∧
      fromEnd (nodeRow 8 11).1 1=12 ∧ fromEnd (nodeRow 0 12).1 2=12 ∧
      f 12=13 ∧ insertAgain H K 12 12=14 := by
  intro H K f q W
  have v : Valid (H++lateRows++[tag]) := valid_iff_syntax.mpr (by decide)
  have w : Valid (W++[q]) := valid_iff_syntax.mpr (by decide)
  have fit := fits_of_copy v (by decide) (by decide)
  have fw := fits_of_copy w (by decide) (by decide)
  have run := straddling_copy_two_placements (I:=[nodeRow 0 7]) (by decide)
    v (by decide) (by decide) (by decide) fit w fw
  have same :
      let i := (H++lateRows).length+1
      let p := i+(H.length+1-cutLo tag)
      let Old := (H.drop (cutLo tag-1)).map (mapRow (act tag))
      let New := (lateRows.take (cutHi tag-(H.length+1))).map (mapRow (act tag))
      W++Old.map (mapRow f)++[nodeRow 0 7].map (mapRow (act q))++New.map (mapRow (insertAgain H K p))=
        W++[nodeRow 5 11,nodeRow 9 12,nodeRow 0 13,nodeRow 0 14] := by decide
  exact ⟨run.trans (congrArg some same),by decide,by decide,by decide,by decide⟩

#print axioms actual_straddle_uses_two_placements
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
