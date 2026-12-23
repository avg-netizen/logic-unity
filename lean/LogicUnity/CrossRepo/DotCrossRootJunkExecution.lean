import LogicUnity.CrossRepo.DotCrossRootJunkUnionHalt
import LogicUnity.CrossRepo.DotCrossRootJunkReactivation
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootJunkWord
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Compose
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal

/-- A wide (five-entry) deletion, with missing pin 1 in the copied
base row, followed by a live predecessor pointer. -/
def wideJunk : Pat := base++[nodeRow 0 3,([0,2,3,4,5],2),nodeRow 4 5]

theorem wide_accepted : (noteFor wideJunk).isSome=true := by decide

theorem wide_note : noteFor wideJunk=some (NONote.ofNat 1) := by decide

theorem resurrection_compare : compareClear (tape [0,3]) (tape outer)=some .lt := by decide

theorem resurrection_note : noteFor (tape outer)=some (_root_.LogicUnity.CrossRepo.PointerCover.Stack.pow
    (_root_.LogicUnity.CrossRepo.PointerCover.Stack.pow (NONote.ofNat 1))) := by decide

theorem nonM_witness_rejected : noteFor mbody=none := by decide

/-- Name the wide deletion example through the actual term-to-walk entry,
not an attached ordinal assumption. -/
theorem wide_name_run : (clearName 100 wideJunk).isSome=true := by decide

#print axioms wide_note
#print axioms resurrection_compare
#print axioms resurrection_note
#print axioms nonM_witness_rejected
#print axioms wide_name_run
end LogicUnity.CrossRepo.DotCrossRootJunkWord
