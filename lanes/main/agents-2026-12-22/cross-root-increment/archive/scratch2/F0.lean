import LogicUnity.CrossRepo.RoadCrossRootIncEps
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.PointerCover.Stack Mixed.Normal
example : Mixed.Normal.form (.raise first) = .move 1 .seed .seed [] := by rfl
example : cmpExpr .seed (.move 1 .seed .seed []) = .lt := by rfl
example : cmpExpr .seed (.move 1 .seed .seed []) = .lt := by decide
#check @Mixed.Normal.form
example : (Mixed.raise first).legal := first_legal
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
