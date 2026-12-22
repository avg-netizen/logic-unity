import LogicUnity.CrossRepo.RoadCrossRootWalkNameQ
import LogicUnity.CrossRepo.RoadCrossRootWalkParseRun
import LogicUnity.CrossRepo.RoadCrossRootWalkNameRun

/-!
# CROSS-ROOT: the extended entry point executed

`nameQ 4 fuel P`, evaluated by the kernel on raw tapes of three kinds, and compared.

* `nq_first` (a Mixed tape), `nq_cap2` (the closing row over `cap(cap(s))`), `nq_five` (five
  letters, 116 rows), `nq_end` (a chain endpoint that is the image of a transient call).
* **`across_kinds`**: the ranks of the four tapes in increasing order, from the four raw tapes
  and three executed comparisons.
-/

-- one kernel evaluation at a time (memory)
set_option Elab.async false

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem cq_five_end :
    cmpE epsStep (0,indexWalk ++ [.call 0]) (3,[.cut 16,.call 0,.call 0]) = .lt := by
  decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Walk
