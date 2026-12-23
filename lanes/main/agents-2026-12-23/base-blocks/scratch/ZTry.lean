import BasesExt
import BasesRun
open LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath
open LogicUnity.CrossRepo LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawIsolatedProduct RawFrozenSuffixCopy
def fT (j : ℕ) : Raw.Pat := [BOGainMultiplication.stub j,back j (j+1)]
def zR : Raw.Pat := closeAt atomRows (fT (slot atomRows))
def zS : Raw.Pat := rootZero++dBase (slot rootZero)
def w : Table := bothTab (firstTab dBase fun f => endpointE dBase f (stem++zR)) (stdTab dBase dBase)
def cS : Raw.Pat := factorRows++dBase (slot factorRows)


def N (f:ℕ) (P : Raw.Pat) := nameN dBase dList [(dBase,w)] f P
#eval [100,400,2000].map fun f => endpointE dBase f (stem++initial zR)
#eval [12,20,40].map fun f => (N f (stem++product zS atomRows))
#eval [12,20,40].map fun f => (N f (inflate (stem++zS) ((stem++rootZero).drop 2)))
#eval [12,20].map fun f => (N f (inflate (stem++zS) ((stem++zS).drop 2)))
#eval [12,20].map fun f => (N f (omegaPointer ((stem++zS).drop 2)))
#eval (List.range 60).map fun f => (N f (inflate (stem++rootZero) ((stem++zS).drop 2))).isSome
#eval (List.range 40).map fun f => (N f (stem++product rootZero zS)).isSome
#eval (List.range 40).map fun f => (N f (stem++layer 1 rootZero zS)).isSome
-- the second step: rank of index 1, not covered
#eval [8,20,40].map fun f => N f (stem++(zS++dBase (slot zS)))
-- the first step and the step over factorRows, by budget
#eval (List.range 14).map fun f => (N f (stem++zS)).isSome
#eval (List.range 14).map fun f => (N f (stem++(factorRows++dBase (slot factorRows)))).isSome
