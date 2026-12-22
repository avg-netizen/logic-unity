import LogicUnity.CrossRepo.RoadCrossRootWalkParse
import LogicUnity.CrossRepo.RoadCrossRootWalkAllRun

/-!
# CROSS-ROOT: the clause on the parser executed

`allWP 4 P fuel`, evaluated by the kernel on raw limit tapes; the sources of the step and of
the index letters have codes below 4, the words are read from the rows.

* `p_cap2` (the closing row over `cap(cap(s))`: rank `ω^3` in the increment; scan code
  50 625 and small code 221 592 999 before; now fuel 29), `p_cap3` (`ω^4`, fuel 30),
  `p_sx` (a step and an index letter, scan code 17 850 625; fuel 33),
  `p_five` (five letters and a closing, 116 rows; fuel 33; the same ordinal and the same
  name as `p_sx`), `p_six` (six letters with an index letter of level one and two closings,
  156 rows; fuel 38), `p_raise` (over the stage-one base, 85 rows; fuel 54, root 1).
* `parsed_denotes`: an executed result denotes the rank of the tape.
-/

-- one kernel evaluation at a time: with parallel elaboration the peak of anonymous memory
-- of this file passes 1.8 GB; sequentially it is 1.45 GB
set_option Elab.async false

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- The step. -/
def wS : SegE (Option Src) := .atom none
/-- The index letter of the seed. -/
def wX : SegE (Option Src) := .atom (some .seed)
/-- The index letter of the source `move seed seed`. -/
def wY : SegE (Option Src) := .atom (some (.mv .seed .seed))

def wFive : SegE (Option Src) := .cat (.cat (.cat wS wX) (.cap (.cat wS wS))) wX
def wSix : SegE (Option Src) := .cap (.cat (.cat wS wY) (.cap (.cat wX (.rep wS 2))))
def wRaise : SegE (Option Src) := .cat (.cap (.cat wS wX)) wS

def cap2Walk : List Step :=
  [.call 0,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 32,
    .call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 33,.call 0,.call 1,.call 0,
    .cut 35,.call 0,.cut 35,.call 0,.cut 35,.call 0,.cut 35]

def cap3Walk : List Step :=
  [.call 0,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 32,
    .call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 33,.call 0,.call 2,.cut 36,
    .call 0,.cut 36,.call 0,.cut 36,.call 0,.cut 36,.call 0,.cut 36]

def sixWalk : List Step :=
  [.call 0,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 32,
    .call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 33,.call 0,.call 0,.call 0,.cut 77,.call 0,
    .cut 77,.call 0,.cut 77,.call 0,.cut 78,.call 0,.call 1,.cut 79,.call 0,.cut 79,.call 0,
    .cut 79,.call 0,.cut 79,.call 0,.cut 79]

def raiseWordWalk : List Step :=
  [.call 0,.call 0,.cut 39,.call 0,.cut 39,.call 0,.cut 39,.call 0,.cut 39,.call 0,.cut 44,
    .call 0,.cut 44,.call 0,.cut 44,.call 0,.cut 44,.call 0,.cut 44,.call 0,.cut 50,.call 0,
    .cut 55,.call 0,.cut 55,.call 0,.cut 55,.call 0,.cut 55,.call 0,.cut 60,.call 0,.cut 60,
    .call 0,.cut 60,.call 0,.cut 60,.call 0,.cut 65,.call 0,.cut 65,.call 0,.cut 66,.call 0,
    .call 1,.cut 67,.call 0,.cut 67,.call 0,.cut 67,.call 0,.cut 67,.call 0,.cut 67]

theorem parsed_denotes {b fuel : ℕ} {P : Pat} {i : CutAddr} (h : allWP b P fuel = some i) :
    ∃ x, HasRankRaw P x ∧ denotesC epsStep i x := allWP_free h

/-- **Rank `ω^3` in the increment**: the closing row over `cap(cap(s))`. -/
theorem p_cap2 : allWP 4 (closeW first (.cap (.cap wS))) 29 = some (0,cap2Walk) := by
  decide +kernel

/-- Rank `ω^4`. -/
theorem p_cap3 : allWP 4 (closeW first (.cap (.cap (.cap wS)))) 30 = some (0,cap3Walk) := by
  decide +kernel

/-- **A step followed by an index letter.** The same ordinal as the letter alone. -/
theorem p_sx : allWP 4 (closeW first (.cat wS wX)) 33 = some (0,indexWalk) := by
  decide +kernel

/-- Five letters and a closing: the same ordinal again. -/
theorem p_five : allWP 4 (closeW first wFive) 33 = some (0,indexWalk) := by
  decide +kernel

/-- Six letters, an index letter of level one, two closings. -/
theorem p_six : allWP 4 (closeW first wSix) 38 = some (0,sixWalk) := by
  decide +kernel

/-- Over the stage-one base. -/
theorem p_raise : allWP 4 (closeW tRaise wRaise) 54 = some (1,raiseWordWalk) := by
  decide +kernel

theorem p_cap2_rank : ∃ x, HasRankRaw (closeW first (.cap (.cap wS))) x ∧
    denotesC epsStep (0,cap2Walk) x := parsed_denotes p_cap2

theorem p_six_rank : ∃ x, HasRankRaw (closeW first wSix) x ∧ denotesC epsStep (0,sixWalk) x :=
  parsed_denotes p_six

theorem p_raise_rank : ∃ x, HasRankRaw (closeW tRaise wRaise) x ∧
    denotesC epsStep (1,raiseWordWalk) x := parsed_denotes p_raise

/-- Executed comparisons: `ω^2 < ω^3 < ω^4` in the increment, below the index letter. -/
theorem cap_chain : cmpCut epsStep (0,capWalk) (0,cap2Walk) = .lt ∧
    cmpCut epsStep (0,cap2Walk) (0,cap3Walk) = .lt ∧
    cmpCut epsStep (0,cap3Walk) (0,indexWalk) = .lt ∧
    cmpCut epsStep (0,indexWalk) (0,sixWalk) = .lt := by
  decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.p_cap2
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.p_cap3
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.p_sx
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.p_five
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.p_six
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.p_raise
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.p_cap2_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.p_six_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.p_raise_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cap_chain
