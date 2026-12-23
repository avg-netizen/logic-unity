import LogicUnity.CrossRepo.RoadCrossRootWqoEname
import LogicUnity.CrossRepo.DotCrossRootGapAll
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.CrossRepo.DotCrossRootGapScalar LogicUnity.CrossRepo.DotCrossRootGapEmit
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
def sh (P : Pat) : String := String.join (P.map fun r => "(" ++ ",".intercalate (r.1.map toString) ++ ")" ++ (if r.2=0 then "" else s!"/{r.2}"))
def cs (P : Pat) : String := match Raw.case P with | .M => "M" | .limit => "L" | .successor => "S" | .del => "D" | .zero => "Z"
#eval sh factorRows
#eval sh rootZero
#eval sh (rootZero++seg rootZero (slot rootZero))
#eval sh zetaRows
#eval sh (towerRows 1)
#eval sh fixedPair
def chainOf : Nat → Pat → List String
  | 0, P => [cs P ++ " " ++ sh (P.drop 3)]
  | k+1, P => (cs P ++ " " ++ sh (P.drop 3)) :: (match rawStep (P.take 7) 0 with | some Q => chainOf k Q | none => [])
#eval (chainOf 12 (stem++factorRows)).forM IO.println
