import OpsRunName
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above.Product
/-! The machine itself: steps until two rows, final counter; every tape is stepped literally. -/
partial def go (t d : ℕ) (s : Pat × ℕ) (j : ℕ) (cap : ℕ) : Option (ℕ × ℕ) := if s.1.length = 2 then some (j,s.2) else if j = cap then none else go t d (rstep t d s) (j+1) cap
#eval [stem,tTwo,tapW,tapW1,tapWW,tapW2].map fun P => (go 1 1 (P,0) 0 1000,go 0 0 (P,0) 0 1000,go 0 1 (P,0) 0 1000)
#eval [stem,tTwo,tapW,tapW1,tapWW].map fun P => (List.range 3).map fun k => go 1 1 (P,k) 0 3000
#eval (go 0 0 (wwT,0) 0 1000,go 0 0 (preW,0) 0 1000)
