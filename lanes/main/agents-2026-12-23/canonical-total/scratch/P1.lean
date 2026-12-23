import UniqMixed
import UniqOut
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print smallTower
#print stp
#print BOPath.Above.Product.atBlock
#check @smallTower_step
#eval cutOf (NONote.ofNat 3).1
#eval cutW (NONote.ofNat 3).1
#eval cutOf omegaNote.1
#eval cutW omegaNote.1
#eval cutOf (powN omegaNote).1
#eval cutOf (ONote.oadd 2 1 1)
#eval cutOf (ONote.oadd 2 2 0)
#eval (LogicUnity.CrossRepo.PointerCover.Stack.lifted epsStep 1) 9
#eval stp 0 [] [] 9
