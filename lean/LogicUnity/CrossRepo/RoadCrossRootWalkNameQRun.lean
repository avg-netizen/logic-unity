import LogicUnity.CrossRepo.RoadCrossRootWalkNameQ
import LogicUnity.CrossRepo.RoadCrossRootWalkParseRun
import LogicUnity.CrossRepo.RoadCrossRootWalkNameRun

/-!
# CROSS-ROOT: the extended entry point executed

`nameQ 4 fuel P`, evaluated by the kernel on raw tapes of three kinds, and compared.

* `nq_first` (a Mixed tape), `nq_cap2` (the closing row over `cap(cap(s))`), `nq_five` (five
  letters and a closing, 116 rows), `nq_end` (a chain endpoint that is the image of a transient call).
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

theorem nq_first : nameQ 4 27 (first.tape epsStep) = some (0,moveWalk ++ [.call 0]) := by
  decide +kernel

theorem nq_cap2 :
    nameQ 4 29 (closeW first (.cap (.cap wS))) = some (0,cap2Walk ++ [.call 0]) := by
  decide +kernel

theorem nq_five : nameQ 4 33 (closeW first wFive) = some (0,indexWalk ++ [.call 0]) := by
  decide +kernel

theorem nq_end : nameQ 4 3 endTape = some (3,[.cut 16,.call 0,.call 0]) := by
  decide +kernel

theorem cq_first_cap2 :
    cmpE epsStep (0,moveWalk ++ [.call 0]) (0,cap2Walk ++ [.call 0]) = .lt := by
  decide +kernel

theorem cq_cap2_five :
    cmpE epsStep (0,cap2Walk ++ [.call 0]) (0,indexWalk ++ [.call 0]) = .lt := by
  decide +kernel

theorem cq_five_end :
    cmpE epsStep (0,indexWalk ++ [.call 0]) (3,[.cut 16,.call 0,.call 0]) = .lt := by
  decide +kernel

/-- **Across the kinds.** A Mixed tape, two limit tapes that are no composite inputs, and a
chain endpoint: their ranks in increasing order. -/
theorem across_kinds {w x y z : O} (rw' : HasRankRaw (first.tape epsStep) w)
    (rx : HasRankRaw (closeW first (.cap (.cap wS))) x) (ry : HasRankRaw (closeW first wFive) y)
    (rz : HasRankRaw endTape z) : w < x ∧ x < y ∧ y < z := by
  have a := nameQ_cmp (P:=first.tape epsStep) (Q:=closeW first (.cap (.cap wS))) (b:=4) (b':=4)
    (fuel:=27) (fuel':=29) (i:=(0,moveWalk ++ [.call 0])) (j:=(0,cap2Walk ++ [.call 0]))
    nq_first nq_cap2 rw' rx
  have c := nameQ_cmp (P:=closeW first (.cap (.cap wS))) (Q:=closeW first wFive) (b:=4) (b':=4)
    (fuel:=29) (fuel':=33) (i:=(0,cap2Walk ++ [.call 0])) (j:=(0,indexWalk ++ [.call 0]))
    nq_cap2 nq_five rx ry
  have d := nameQ_cmp (P:=closeW first wFive) (Q:=endTape) (b:=4) (b':=4)
    (fuel:=33) (fuel':=3) (i:=(0,indexWalk ++ [.call 0])) (j:=(3,[.cut 16,.call 0,.call 0]))
    nq_five nq_end ry rz
  rw [cq_first_cap2] at a
  rw [cq_cap2_five] at c
  rw [cq_five_end] at d
  exact ⟨a,c,d⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nq_first
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nq_cap2
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nq_five
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nq_end
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cq_first_cap2
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cq_cap2_five
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cq_five_end
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.across_kinds
