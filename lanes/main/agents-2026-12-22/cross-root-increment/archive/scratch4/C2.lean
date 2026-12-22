import LogicUnity.CrossRepo.RoadCrossRootIncOmega
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawIsolatedProduct
def t1rows : Pat := [nodeRow 0 3,([0,1,3,4,5],2)]
#eval (stableOK (base ++ t1rows), stableOK mstar, stableOK (omegaPointer t1rows), unaryRank 16 (base ++ t1rows), isolatedOK t1rows)
#eval (OmegaLinedSeeds.patternSyntax (omegaPointer t1rows), stableOK (base ++ RawTransientClosure.copies 3 mrows 2), stableOK (base ++ RawTransientClosure.copies 3 t1rows 2))
#eval (recognized epsStep mstar, recognized epsStep mbody)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
