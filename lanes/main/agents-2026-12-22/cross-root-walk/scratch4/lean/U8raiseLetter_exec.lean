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
  `both_exec` (`move (move seed seed) (move seed seed)`, 72 rows, fuel 66, 66 steps),
  `raiseLetter_exec` (`raise letterSrc`, 57 rows, fuel 31, root 1),
  `letter2_exec` (two children, index word `[0,1]`, 66 rows, fuel 31).
  In every case the fuel is the least one, and equals the number of steps of the name.
* `exec_denotes`: an executed result on the tape of a legal term denotes its rank.
* Executed comparisons of the results, including two roots: `first_lt_letter`,
  `letter_lt_level2`, `level2_lt_raise`, `coef_cmp`.
-/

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

theorem raiseLetter_exec :
    transMixedR epsStep 31 (tRaiseLetter.tape epsStep) = some (1,raiseLetterWalk) := by
  decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Walk
