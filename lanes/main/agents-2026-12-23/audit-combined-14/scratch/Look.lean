import LogicUnity.CrossRepo.RoadMixedFastTape
open LogicUnity.CrossRepo.RoadMixedFast LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse

/-- All lists of n events whose links point back; a child is only counted. -/
def evs : ℕ → List Events
  | 0 => [[]]
  | n + 1 => (evs n).flatMap fun s => (s ++ [.kid .seed]) :: (List.range n).map fun j => s ++ [.link j]

/-- For words with n events: least cost of `FS.read`, to be compared with n(n-1)/2, the cost to look up the children in a list. -/
def least (n : ℕ) : ℕ := (evs n).foldl (fun m s => min m (FS.read s.length (spell s)).2) 1000000
#eval (List.range 9).map fun n => (n, (evs n).length, least n, n * (n - 1) / 2)

-- `<` on notations: how it is decided
example (a b : NONote) : Decidable (a < b) := inferInstance
#print axioms decodeFast_cost
#check @decodeFast_eq
#check @decodeFast_cost
#check @rewriteFast_eq
#check @rewriteFast_cost
#check @compareFast_eq
#check @compareFast_cost
#check @canonQi_cost
#check @cmpQi_cost
-- counted runs: a longer word of links only, d = n, cost of the script against the look-ups
#eval (List.range 6).map fun k => let n := 20 * (k + 1); let s : Events := .kid .seed :: (List.range (n - 1)).map .link; (n, (FS.read s.length (spell s)).2, n * (n - 1) / 2)
