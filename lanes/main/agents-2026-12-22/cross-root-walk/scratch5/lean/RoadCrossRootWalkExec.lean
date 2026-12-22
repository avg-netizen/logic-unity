import LogicUnity.CrossRepo.RoadCrossRootWalkCompile
import LogicUnity.CrossRepo.RoadCrossRootWalkRun

/-!
# CROSS-ROOT: the Mixed translator executed

`transMixedR epsStep fuel P`, evaluated by the kernel on raw Mixed tapes: the tape is parsed
by `describe`, compiled by `writeExprR`, and the block it builds is named by the navigator.
No source and no image is supplied.

* `first_exec` (`move seed seed`, 24 rows, fuel 27, 27 steps, root 0),
  `letter_exec` (`letterSrc`, one child and index word `[0]`, 45 rows, fuel 31, 31 steps),
  `raise_exec` (`raise (move seed seed)`, 30 rows, fuel 27, 27 steps, root 1),
  `level2_exec` (`move (move seed seed) seed`, 56 rows, fuel 47, 47 steps),
  `coef_exec` (`move seed (move seed seed)`, 40 rows, fuel 39, 39 steps),
  (`move (move seed seed) (move seed seed)`, 72 rows, fuel 66, 66 steps: by the interpreter
  only; the kernel evaluation was removed in round 5 for its memory),
  `raiseLetter_exec` (`raise letterSrc`, 57 rows, fuel 31, root 1),
  `letter2_exec` (two children, index word `[0,1]`, 66 rows, fuel 31).
  In every case the fuel is the least one, and equals the number of steps of the name.
* `exec_denotes`: an executed result on the tape of a legal term denotes its rank.
* Executed comparisons of the results, including two roots: `first_lt_letter`,
  `letter_lt_level2`, `level2_lt_raise`, `coef_cmp`.
-/

-- one kernel evaluation at a time: in parallel the peak of anonymous memory passes the limit
set_option Elab.async false

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O}

/-- An executed result on the tape of a legal Mixed term denotes the rank of the term. -/
theorem exec_denotes (g : Jumps T F) {p : Mixed} (v : p.legal) {fuel : ℕ} {i : CutAddr}
    (k : transMixedR T fuel (p.tape T) = some i) : denotesC T i (p.rank F) := by
  obtain ⟨_,_,x,rx,dx,_⟩ := transMixedR_sound g k
  rwa [hasRankRaw_unique rx (Mixed.literal g p v).2] at dx

def tRaise : Mixed := .raise first
def tLevel2 : Mixed := .move first .seed 0 Fin.elim0 []
def tCoef : Mixed := .move .seed first 0 Fin.elim0 []
def tBoth : Mixed := .move first first 0 Fin.elim0 []
def tRaiseLetter : Mixed := .raise letterSrc
def tLetter2 : Mixed := .move .seed .seed 2 (fun _ => .seed) [0,1]

theorem letter_legal : letterSrc.legal := (Mixed.ok_iff _).mp (by decide)
theorem tRaise_legal : tRaise.legal := (Mixed.ok_iff _).mp (by decide)
theorem tLevel2_legal : tLevel2.legal := (Mixed.ok_iff _).mp (by decide)
theorem tCoef_legal : tCoef.legal := (Mixed.ok_iff _).mp (by decide)
theorem tBoth_legal : tBoth.legal := (Mixed.ok_iff _).mp (by decide)
theorem tRaiseLetter_legal : tRaiseLetter.legal := (Mixed.ok_iff _).mp (by decide)
theorem tLetter2_legal : tLetter2.legal := (Mixed.ok_iff _).mp (by decide)

def letterWalk : List Step :=
  [.call 0,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 32,
    .call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 37,.call 0,.cut 37,.call 0,
    .cut 37,.call 0,.cut 37,.call 0,.cut 37,.call 0,.cut 37,.call 0,.cut 37]

def raiseWalk : List Step :=
  [.call 0,.call 0,.cut 39,.call 0,.cut 39,.call 0,.cut 39,.call 0,.cut 39,.call 0,.cut 44,
    .call 0,.cut 44,.call 0,.cut 44,.call 0,.cut 44,.call 0,.cut 44,.call 0,.cut 44,.call 0,
    .cut 44,.call 0,.cut 44,.call 0,.cut 44]

def coefWalk : List Step :=
  [.call 0,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 28,.call 0,.call 0,
    .call 0,.cut 67,.call 0,.cut 67,.call 0,.cut 67,.call 0,.cut 67,.call 0,.cut 67,.call 0,
    .cut 67,.call 0,.cut 67,.call 0,.cut 67,.call 0,.cut 67,.call 0,.cut 67,.call 0,.cut 67,
    .call 0,.cut 67,.call 0,.cut 67,.call 0,.cut 67]

def bothWalk : List Step :=
  [.call 1,.cut 29,.call 0,.call 0,.cut 52,.call 0,.cut 52,.call 0,.cut 52,.call 0,.cut 52,
    .call 0,.cut 57,.call 0,.cut 57,.call 0,.cut 57,.call 0,.cut 57,.call 0,.cut 57,.call 0,
    .cut 57,.call 0,.cut 57,.call 0,.cut 57,.call 0,.cut 57,.call 0,.call 0,.cut 80,.call 0,
    .cut 80,.call 0,.cut 80,.call 0,.cut 80,.call 0,.cut 85,.call 0,.cut 85,.call 0,.cut 85,
    .call 0,.cut 85,.call 0,.cut 85,.call 0,.cut 85,.call 0,.cut 85,.call 0,.cut 85,.call 0,
    .cut 85,.call 0,.cut 85,.call 0,.cut 85,.call 0,.cut 85,.call 0,.cut 85,.call 0,.cut 85]

def raiseLetterWalk : List Step :=
  [.call 0,.call 0,.cut 39,.call 0,.cut 39,.call 0,.cut 39,.call 0,.cut 39,.call 0,.cut 44,
    .call 0,.cut 44,.call 0,.cut 44,.call 0,.cut 44,.call 0,.cut 49,.call 0,.cut 49,.call 0,
    .cut 49,.call 0,.cut 49,.call 0,.cut 49,.call 0,.cut 49,.call 0,.cut 49]

def letter2Walk : List Step :=
  [.call 0,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 32,
    .call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 37,.call 0,.cut 37,.call 0,
    .cut 37,.call 1,.cut 58,.call 0,.cut 58,.call 0,.cut 58,.call 0,.cut 58]

/-- **`move seed seed`, from the raw tape.** -/
theorem first_exec : transMixedR epsStep 27 (first.tape epsStep) = some (0,moveWalk) := by
  decide +kernel

theorem first_low : transMixedR epsStep 26 (first.tape epsStep) = none := by
  decide +kernel

/-- **A tape with an index word.** -/
theorem letter_exec : transMixedR epsStep 31 (letterSrc.tape epsStep) = some (0,letterWalk) := by
  decide +kernel

/-- **A stage-one tape**: the name is in root 1. -/
theorem raise_exec : transMixedR epsStep 27 (tRaise.tape epsStep) = some (1,raiseWalk) := by
  decide +kernel

/-- **Level two.** The result is the walk that `moveSeed_run` found from the image. -/
theorem level2_exec : transMixedR epsStep 47 (tLevel2.tape epsStep) = some (0,moveSeedWalk) := by
  decide +kernel

theorem coef_exec : transMixedR epsStep 39 (tCoef.tape epsStep) = some (0,coefWalk) := by
  decide +kernel

-- `both_exec : transMixedR epsStep 66 (tBoth.tape epsStep) = some (0,bothWalk)` was here in
-- round 2. Checked alone, its kernel evaluation needs more than 1.8 GB of anonymous memory, so
-- it is removed (round 5); the equation is recorded in the lane's note as a run of the
-- interpreter.

theorem raiseLetter_exec :
    transMixedR epsStep 31 (tRaiseLetter.tape epsStep) = some (1,raiseLetterWalk) := by
  decide +kernel

theorem letter2_exec : transMixedR epsStep 31 (tLetter2.tape epsStep) = some (0,letter2Walk) := by
  decide +kernel

theorem first_rank : denotesC epsStep (0,moveWalk) (first.rank (fun x => ε_ x)) :=
  exec_denotes epsilon_jump first_legal first_exec

theorem letter_rank : denotesC epsStep (0,letterWalk) (letterSrc.rank (fun x => ε_ x)) :=
  exec_denotes epsilon_jump letter_legal letter_exec

theorem raise_rank : denotesC epsStep (1,raiseWalk) (tRaise.rank (fun x => ε_ x)) :=
  exec_denotes epsilon_jump tRaise_legal raise_exec

theorem level2_rank : denotesC epsStep (0,moveSeedWalk) (tLevel2.rank (fun x => ε_ x)) :=
  exec_denotes epsilon_jump tLevel2_legal level2_exec

/-! ## Executed comparisons of the results -/

theorem first_lt_letter : cmpCut epsStep (0,moveWalk) (0,letterWalk) = .lt := by
  decide +kernel

theorem letter_lt_level2 : cmpCut epsStep (0,letterWalk) (0,moveSeedWalk) = .lt := by
  decide +kernel

/-- Across two roots. -/
theorem level2_lt_raise : cmpCut epsStep (0,moveSeedWalk) (1,raiseWalk) = .lt := by
  decide +kernel

theorem coef_cmp : cmpCut epsStep (0,moveWalk) (0,coefWalk) = .lt := by
  decide +kernel

theorem lt_of_cmp (g : Jumps T F) {i j : CutAddr} {a b : O} (h : cmpCut T i j = .lt)
    (p : denotesC T i a) (q : denotesC T j b) : a < b := by
  have c := cmpCut_spec g p q
  rwa [h] at c

/-- The order of the four ranks, from the executed comparisons. -/
theorem executed_order :
    first.rank (fun x => ε_ x) < letterSrc.rank (fun x => ε_ x) ∧
      letterSrc.rank (fun x => ε_ x) < tLevel2.rank (fun x => ε_ x) ∧
      tLevel2.rank (fun x => ε_ x) < tRaise.rank (fun x => ε_ x) :=
  ⟨lt_of_cmp (i:=(0,moveWalk)) (j:=(0,letterWalk)) epsilon_jump first_lt_letter first_rank
      letter_rank,
    lt_of_cmp (i:=(0,letterWalk)) (j:=(0,moveSeedWalk)) epsilon_jump letter_lt_level2 letter_rank
      level2_rank,
    lt_of_cmp (i:=(0,moveSeedWalk)) (j:=(1,raiseWalk)) epsilon_jump level2_lt_raise level2_rank
      raise_rank⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.exec_denotes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.first_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.first_low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.letter_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.raise_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.level2_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.coef_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.raiseLetter_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.letter2_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.first_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.letter_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.raise_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.level2_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.first_lt_letter
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.letter_lt_level2
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.level2_lt_raise
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.coef_cmp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.executed_order
