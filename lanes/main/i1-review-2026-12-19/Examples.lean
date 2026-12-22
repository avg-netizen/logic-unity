import LogicUnity.CrossRepo.PointerCoverSearch
import LogicUnity.CrossRepo.PointerCoverSharp
open LogicUnity.CrossRepo.PointerCover.Stack
#eval ProofWord.threshold (fun _ => 0)
#eval ProofWord.threshold (fun _ => 1)
#eval note [0,0,3,4]
#eval note [0,0,4,3]
#eval test [0,3,4] [0,0,3,4]
#eval (Mixed.sample 2 1).ok
#eval Mixed.test (Mixed.sample 1 1) (Mixed.sample 2 1)
#eval Mixed.test (Mixed.sample 2 1) (Mixed.sample 1 1)
open LogicUnity.CrossRepo.BOPath.Above.Product
#eval ((Mixed.sample 2 1).tape epsStep).length
