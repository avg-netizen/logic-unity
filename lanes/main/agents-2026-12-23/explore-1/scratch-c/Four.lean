import LogicUnity.CrossRepo.GeminiCrossRootFourRanked
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc
def short (P : LogicUnity.TrackA.Raw.Pat) : Bool := P.dropLast.all fun r => decide (r.1.length ≤ 4)
#eval (Count.tapes 2).length
#eval ((Count.tapes 2).filter short).length
#eval (((Count.tapes 2).filter fun P => !short P).map fun P => (P.drop 2, decide (LogicUnity.TrackA.Raw.case P = .successor), decide (P ∈ Count.mid4), decide (P ∈ Count.leaf4), decide (P ∈ Count.long4++Count.open4)))
#check @Count.tapes_iff
#check @Count.four_rows
#print RoadCrossRoot.Open.FourExact
