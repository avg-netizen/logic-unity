import LogicUnity.CrossRepo.RoadCrossRootMain
import LogicUnity.CrossRepo.RoadCrossRootUniqHalf
import LogicUnity.CrossRepo.RoadCrossRootOpsArith
-- Examples of EXPOSITION.md that the tool does not print
open LogicUnity LogicUnity.TrackA LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
def two : ONote := .oadd 0 2 0
#eval stem ++ tapeS (.low 0)
#eval canonF (stem ++ tapeS (.low 0))
#eval stem ++ tapeS (.low (NONote.ofNat 1))
#eval stem ++ tapeS (.low (NONote.ofNat 2))
#eval canonF (stem ++ tapeS (.low (NONote.ofNat 2)))
#eval stem ++ Compose.Tm.pTape (.ep (NONote.ofNat 2) .z)
#eval canonF (stem ++ factorRows)
#eval (canonF (stem ++ factorRows)).map List.length
#eval RankWidth.seed
