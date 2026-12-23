import PlainTrees
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Plain
def C5 : Tape := eight.drop 3
def X31 : Tape := C5 ++ jump 1 C5 C5 9 ++ [link 9 31]
#eval (X31.length+3, X31.getLast?, decide (jump 1 C5 C5 9 = (Calc.Gen.Sp.ins 1 (.leaf C5 0) (.leaf C5 0)).step 9))
#eval (Calc.Gen.descT X31).isSome
#eval (Calc.Gen.descT C5).isSome
#eval (List.range 3).map fun n => (T n).length
