import BasesPower
import BasesZeta
open LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath
open LogicUnity.CrossRepo LogicUnity.TrackA LogicUnity.TrackA.Raw
def Z : Raw.Pat := [([0, 1, 2, 3, 4, 5], 3), ([3, 4, 5, 6], 1), ([3, 4, 5, 6, 7], 2), ([3, 4, 5, 7, 8], 2)]
def nm (T) (f:ℕ) (U : Raw.Pat) := (endpointE T f (stem++U)).map fun i => (i.1,i.2.length)
#eval factorRows
#eval rootZero
#eval (nm epsStep 60 factorRows, nm epsStep 60 (Product.advance factorRows), nm epsStep 60 (ready factorRows), nm epsStep 60 (ready (ready factorRows)))
#eval (nm dBase 60 factorRows, nm dBase 60 (Product.advance factorRows), nm dBase 60 (ready factorRows), nm dBase 60 (ready (ready factorRows)))
#eval (List.range 4).map fun n => (nm epsStep 80 (Product.advance (posBase epsStep n)),nm dBase 80 (Product.advance (posBase dBase n)), nm dBase 80 (ready (ready (posBase dBase n))))
def A : ℕ → Raw.Pat | 0 => Z | 1 => rootZero | _ => factorRows
def iz := (endpointE dBase 60 (stem++Z)).getD (0,[])
def i0 := (endpointE dBase 60 (stem++rootZero)).getD (0,[])
#eval (iz,i0,expR dBase A 40 iz, expR dBase A 40 i0, opR dBase A .mul 40 iz i0,opR dBase A .pow 40 iz iz)
