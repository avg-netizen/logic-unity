import BasesZeta
open LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath
open LogicUnity.CrossRepo LogicUnity.TrackA LogicUnity.TrackA.Raw
def walkTape (i : CutAddr) : Raw.Pat := ((cwalk (family dBase i.1) i.2).getD []).drop 3
def nm (f:ℕ) (U : Raw.Pat) := endpointE dBase f (stem++U)
def tw : Option Raw.Pat := (timesOmegaR dBase 30 zetaWalk).map walkTape
#eval tw
def Z : Raw.Pat := (tw.getD []).dropLast
#eval Z
#eval nm 60 Z
#eval (nm 60 (initial Z), nm 60 (ready Z), nm 60 (Product.advance Z), nm 60 (ready zetaRows), nm 60 (Product.advance zetaRows), nm 60 (initial zetaRows))
#eval (nm 60 (product Z Z), nm 60 (Z++feed epsStep (slot Z)), nm 60 (Z++dBase (slot Z)))
#eval (nm 60 Z).map fun i => cmpE dBase i zetaWalk
