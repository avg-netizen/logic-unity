import LogicUnity.CrossRepo.RoadCrossRootOpsReachEx
import LogicUnity.CrossRepo.RoadCrossRootOpsNames
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot.Walk Joint Compose
#print LogicUnity.TrackA.Raw.Case
#check @nameCl
#eval stem
#eval base
#eval sevenT
#eval M sevenT
def chain : ℕ → Pat → List Pat
 | 0, P => [P]
 | k+1, P => match childOf P with | none => [P] | some Q => P :: chain k Q
#eval (chain 6 sevenT).map fun P => (P.length, reprStr (Raw.case P), askB leafAT 8 P)
#eval (chain 6 sevenT)
#eval askB leafAT 8 (stem++cubeU)
#eval leafAT (stem++cubeU)
#eval (chain 4 (stem++cubeU)).map fun P => (P.length, reprStr (Raw.case P), askB leafAT 8 P, leafAT P)
#eval (chain 4 (stem++cubeU))
def L3 := (chain 6 sevenT).getLast!
#eval [0,1].map fun i => (rawStep L3 i).map fun P => (P.length, reprStr (Raw.case P), askB leafAT 8 P)
def W3 : Pat := [([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([0,1,2,3,6,7],3)]
#eval (Calc.ready W3, askB leafAT 8 (stem ++ Calc.ready W3), (Comp.rdP (Calc.ready W3)).isSome)
#eval family epsStep 0
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
