import LogicUnity.CrossRepo.RoadCrossRootWalkAll
import LogicUnity.CrossRepo.RoadCrossRootWalkLimitRun

/-!
# CROSS-ROOT: the general one-function clause executed

`allWR P fuel`, evaluated by the kernel on raw limit tapes.

* `all_missed_exec` (`missed epsStep`, fuel 29: the name `twinWalk`),
  `all_letterBase_exec` (a base outside every finite window, fuel 35),
  **`all_raise_exec`** (a base above the step, the stage-one tape `raise (move seed seed)`:
  fuel 49, 49 steps, root 1), `all_index_exec` (a word that is one index letter: fuel 257,
  33 steps; the fuel is the code of the word in the scan), `all_raiseCap_exec` (the closed
  step over the stage-one base: fuel 124, 50 steps, root 1).
* `all_denotes`: an executed result on a tape of the class denotes the rank of the tape.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- The closing row over a word with index letters, in the first inscribed step, over the
rows of the Mixed term `M`. -/
def closeW (M : Mixed) (e : SegE (Option Src)) : Pat :=
  stem ++ closeAt (M.rows epsStep)
    (e.den (advAtoms (gStep .seed .seed) LX) (slot (M.rows epsStep)))

theorem closeW_class (M : Mixed) (e : SegE (Option Src))
    (rc : recognized epsStep (stem ++ M.rows epsStep) = true) : AllW (closeW M e) :=
  ⟨M.rows epsStep,.seed,.seed,e,rfl,rfl,rfl,rc⟩

/-- An executed result on a tape of the class denotes the rank of the tape. -/
theorem all_denotes {P : Pat} (K : AllW P) {fuel : ℕ} {i : CutAddr}
    (k : allWR P fuel = some i) : ∃ x, HasRankRaw P x ∧ denotesC epsStep i x := by
  obtain ⟨x,tg,_⟩ := allW_names K
  exact ⟨x,tg.2.1,allWR_safe tg k⟩

def raiseBaseWalk : List Step :=
  [.call 0,.call 0,.cut 39,.call 0,.cut 39,.call 0,.cut 39,.call 0,.cut 39,.call 0,.cut 44,
    .call 0,.cut 44,.call 0,.cut 44,.call 0,.cut 44,.call 0,.cut 44,.call 0,.cut 50,.call 0,
    .cut 55,.call 0,.cut 55,.call 0,.cut 55,.call 0,.cut 55,.call 0,.cut 60,.call 0,.cut 60,
    .call 0,.cut 60,.call 0,.cut 60,.call 0,.cut 61,.call 0,.call 0,.call 0,.cut 61,.call 0,
    .cut 61,.call 0,.cut 61,.call 0,.cut 61]

def indexWalk : List Step :=
  [.call 0,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 32,
    .call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 37,.call 0,.cut 37,.call 0,
    .cut 38,.call 0,.call 0,.call 0,.cut 38,.call 0,.cut 38,.call 0,.cut 38,.call 0,.cut 38]

def raiseCapWalk : List Step :=
  [.call 0,.call 0,.cut 39,.call 0,.cut 39,.call 0,.cut 39,.call 0,.cut 39,.call 0,.cut 44,
    .call 0,.cut 44,.call 0,.cut 44,.call 0,.cut 44,.call 0,.cut 44,.call 0,.cut 50,.call 0,
    .cut 55,.call 0,.cut 55,.call 0,.cut 55,.call 0,.cut 55,.call 0,.cut 60,.call 0,.cut 60,
    .call 0,.cut 60,.call 0,.cut 60,.call 0,.cut 61,.call 0,.call 1,.cut 62,.call 0,.cut 62,
    .call 0,.cut 62,.call 0,.cut 62,.call 0,.cut 62]

theorem all_missed_exec : allWR (missed epsStep) 29 = some (0,twinWalk) := by
  decide +kernel

theorem all_letterBase_exec : allWR (closeW letterSrc (.atom none)) 35 = some (0,letterBaseWalk) := by
  decide +kernel

/-- **A base above the step.** The name is in root 1. -/
theorem all_raise_exec : allWR (closeW tRaise (.atom none)) 49 = some (1,raiseBaseWalk) := by
  decide +kernel

/-- A word that is one index letter. -/
theorem all_index_exec : allWR (closeW first (.atom (some .seed))) 257 = some (0,indexWalk) := by
  decide +kernel

theorem all_raiseCap_exec :
    allWR (closeW tRaise (.cap (.atom none))) 124 = some (1,raiseCapWalk) := by
  decide +kernel

theorem raise_recognized : recognized epsStep (stem ++ tRaise.rows epsStep) = true := by
  decide +kernel

theorem first_recognized : recognized epsStep (stem ++ first.rows epsStep) = true := by
  decide +kernel

theorem all_raise_rank : ∃ x, HasRankRaw (closeW tRaise (.atom none)) x ∧
    denotesC epsStep (1,raiseBaseWalk) x :=
  all_denotes (closeW_class _ _ raise_recognized) all_raise_exec

theorem all_index_rank : ∃ x, HasRankRaw (closeW first (.atom (some .seed))) x ∧
    denotesC epsStep (0,indexWalk) x :=
  all_denotes (closeW_class _ _ first_recognized) all_index_exec

theorem all_raiseCap_rank : ∃ x, HasRankRaw (closeW tRaise (.cap (.atom none))) x ∧
    denotesC epsStep (1,raiseCapWalk) x :=
  all_denotes (closeW_class _ _ raise_recognized) all_raiseCap_exec

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.all_denotes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.all_missed_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.all_letterBase_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.all_raise_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.all_index_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.all_raiseCap_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.all_raise_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.all_index_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.all_raiseCap_rank
