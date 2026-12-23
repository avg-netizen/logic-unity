import LogicUnity.CrossRepo.RoadCrossRootWqoFzeta
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
#eval repr (Raw.case (stem++factorRows))
#eval (rawStep (stem++factorRows) 0).map fun Q => (Q.length, (Q.take 7 == (stem++factorRows).take 7), hops Q [(7,0),(7,0),(7,1),(8,0),(8,0),(10,0),(11,0),(11,0),(11,0)] == some (stem++nextTwo))
