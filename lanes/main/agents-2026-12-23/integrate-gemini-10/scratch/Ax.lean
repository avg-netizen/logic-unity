import LogicUnity.CrossRepo.GeminiWallsCrossingGeTwo
import LogicUnity.CrossRepo.RoadRowCrossing
-- no `open` here, so that the axioms are printed with their full names
#print axioms LogicUnity.CrossRepo.GeminiWallsCrossingGeTwo.crossing_row_ge_two
#print axioms LogicUnity.CrossRepo.GeminiWallsCrossingGeTwo.row_three_exact_of_crossing
#print axioms LogicUnity.CrossRepo.GeminiWallsCrossingGeTwo.crossing_row_four
#print axioms LogicUnity.CrossRepo.RoadRowCrossing.crossing_row
open Lean Elab Command in
run_cmd do
  let ax ← liftCoreM (collectAxioms ``LogicUnity.CrossRepo.GeminiWallsCrossingGeTwo.crossing_row_ge_two)
  for a in ax do logInfo m!"{repr a}"
