import LogicUnity.CrossRepo.RoadCrossRootWalkName
import LogicUnity.CrossRepo.RoadCrossRootWalkHalt
import LogicUnity.CrossRepo.RoadCrossRootWalkAllRun

/-!
# CROSS-ROOT: the entry point executed

`nameR fuel P`, evaluated by the kernel on raw tapes of four kinds.

* `name_first`: a Mixed tape (`move seed seed`, fuel 27). `name_missed`: the limit tape
  `missed epsStep`, which is no composite input (fuel 29). `name_end`: a chain endpoint that
  is the image of a transient call (33 rows, fuel 3, three steps from root 3);
  `end_no_child`: it is the child of no successor call in the cone of root 0, so it has no
  name of the earlier form there. `name_root`: the chain root 0 itself, named in root 1 by
  one cut.
* **`mixed_pair`**: the rank of the Mixed tape is below the rank of `missed epsStep`, from
  the executed comparison of the two results. `cmp_end_first`, `cmp_missed_root`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- The tape after two calls from the chain root 0: the self-position tape over the first
self-position base. It is the image of a transient call. -/
def endTape : Pat :=
  stem ++ (pb epsStep 0 ++ Product.attach (atBlock (pb epsStep 0)) epsStep (slot (pb epsStep 0)))

theorem endTape_walk : cwalk (family epsStep 0) [.call 0,.call 0] = some endTape := by
  decide +kernel

/-- A Mixed tape. -/
theorem name_first : nameR 27 (first.tape epsStep) = some (0,moveWalk ++ [.call 0]) := by
  decide +kernel

/-- The limit tape that `transFirst` misses. -/
theorem name_missed : nameR 29 (missed epsStep) = some (0,twinWalk ++ [.call 0]) := by
  decide +kernel

/-- A chain endpoint that is the image of a transient call. -/
theorem name_end : nameR 3 endTape = some (3,[.cut 16,.call 0,.call 0]) := by
  decide +kernel

/-- The chain root 0, named in root 1. -/
theorem name_root : nameR 1 (family epsStep 0) = some (1,[.cut 16]) := by
  decide +kernel

theorem end_decided : navD 60 (family epsStep 0) endTape = some none := by
  decide +kernel

/-- The endpoint is the child of no successor call in the cone of root 0. -/
theorem end_no_child : ¬ ∃ Q, Reaches (family epsStep 0) Q ∧ Raw.case Q = .successor ∧
    Q.dropLast = endTape :=
  (navD_decides (rootAt epsilon_jump 0).1 endTape).mp ⟨60,end_decided⟩

theorem cmp_first_missed :
    cmpE epsStep (0,moveWalk ++ [.call 0]) (0,twinWalk ++ [.call 0]) = .lt := by
  decide +kernel

theorem cmp_missed_end :
    cmpE epsStep (0,twinWalk ++ [.call 0]) (3,[.cut 16,.call 0,.call 0]) = .lt := by
  decide +kernel

theorem cmp_end_root : cmpE epsStep (3,[.cut 16,.call 0,.call 0]) (1,[.cut 16]) = .lt := by
  decide +kernel

/-- **A mixed pair, compared from the two raw tapes.** -/
theorem mixed_pair {x y : O} (rx : HasRankRaw (first.tape epsStep) x)
    (ry : HasRankRaw (missed epsStep) y) : x < y := by
  have c := nameR_cmp (P:=first.tape epsStep) (Q:=missed epsStep) (fuel:=27) (fuel':=29)
    (i:=(0,moveWalk ++ [.call 0])) (j:=(0,twinWalk ++ [.call 0])) name_first name_missed rx ry
  rwa [cmp_first_missed] at c

/-- The rank of `missed epsStep` is below the rank of the endpoint, which is below the rank
of the chain root 0. -/
theorem missed_below_end {x y z : O} (rx : HasRankRaw (missed epsStep) x)
    (ry : HasRankRaw endTape y) (rz : HasRankRaw (family epsStep 0) z) : x < y ∧ y < z := by
  have c := nameR_cmp (P:=missed epsStep) (Q:=endTape) (fuel:=29) (fuel':=3)
    (i:=(0,twinWalk ++ [.call 0])) (j:=(3,[.cut 16,.call 0,.call 0])) name_missed name_end rx ry
  have d := nameR_cmp (P:=endTape) (Q:=family epsStep 0) (fuel:=3) (fuel':=1)
    (i:=(3,[.cut 16,.call 0,.call 0])) (j:=(1,[.cut 16])) name_end name_root ry rz
  rw [cmp_missed_end] at c
  rw [cmp_end_root] at d
  exact ⟨c,d⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.endTape_walk
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.name_first
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.name_missed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.name_end
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.name_root
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.end_decided
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.end_no_child
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cmp_first_missed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cmp_missed_end
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cmp_end_root
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.mixed_pair
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.missed_below_end
