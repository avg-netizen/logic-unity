import LogicUnity.CrossRepo.RoadCrossRootWqoFine
import LogicUnity.CrossRepo.RoadCrossRootWqoReadEx
import LogicUnity.CrossRepo.RoadCrossRootPureRed
import LogicUnity.CrossRepo.RoadCrossRootPureNot
import LogicUnity.CrossRepo.RoadCrossRootLeafRun
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#check @Wd.inc_unique
#check @red_inc
#check @RedOK
#check @at_all
#check @descT_iff
#check @Wd.nf_ok
#print Wd.red
#check @BOPath.Above.Product.product
#check @cnfAdd_spec
#check @Good.val_add
#check @red_tree
#check @Co.dpC
#check @Co.top
#check @Co.am
#check @Co.prt
#check @clM
#check @capsP
#eval (smallG (rowsFuel 1) c34).isSome
#eval (smallG (rowsFuel 2) [nodeRow 3 4,nodeRow 4 5]).isSome
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
