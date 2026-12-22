import LogicUnity.CrossRepo.PointerCoverPeak
import LogicUnity.CrossRepo.BOPathCalibrateLarge
import LogicUnity.CrossRepo.BOPathProjectionDichotomy
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open BOPath BOPath.Above.Product PointerCover.Stack
def family (T : ℕ → Pat) (n : ℕ) : Pat :=
  stem ++ (factorRows ++ largeRows (lifted T n) (slot factorRows))
#eval stem
#eval factorRows
#eval slot factorRows
#eval (family epsStep 0).drop (stem ++ factorRows).length
#eval (family epsStep 1).drop (stem ++ factorRows).length
#eval (family epsStep 2).drop (stem ++ factorRows).length
