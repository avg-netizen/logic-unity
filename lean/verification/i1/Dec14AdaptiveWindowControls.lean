import LogicUnity.CrossRepo.RawAdaptiveShadow

open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawAdaptiveShadow
open LogicUnity.CrossRepo.RawPointerWords

def windowPair (P Q : Pat) : ℕ → Pat
  | 0 => P
  | _+1 => Q

/-- info: true -/
#guard_msgs in
#eval windowFeasible (windowPair adaptiveInput adaptiveOutput) 0 1

/-- info: false -/
#guard_msgs in
#eval windowFeasible (windowPair forcedInput forcedOutput) 0 1

/-- info: (true, true, false) -/
#guard_msgs in
#eval (windowFeasible twoWindowTape 0 1, windowFeasible twoWindowTape 1 1,
  windowFeasible twoWindowTape 0 2)

/-- info: [[0, 3, 4, 0, 6, 6], [0, 3, 4, 0, 6, 7]] -/
#guard_msgs in
#eval (reachableLifts twoWindowTape 0 1).map fun q => decode q.val

/-- info: [[0, 3, 4, 4, 6, 6], [0, 3, 4, 4, 6, 7], [0, 3, 4, 5, 6, 6], [0, 3, 4, 5, 6, 7]] -/
#guard_msgs in
#eval ((candidates twoWindowQ).filter (fun p => !(advanceLifts [p] twoWindowR).isEmpty)).map
  fun q => decode q.val
