import LogicUnity.CrossRepo.RoadCrossRootOpsReachEx
import LogicUnity.CrossRepo.RoadCrossRootPlainMainProof
/-!
# CROSS-ROOT: the tape with seven rows outside `OrdA` has a name, and why it is outside

`sevenT` (7 rows, rank `ω^ω^3`, `Count.sevenT_spec`) is outside `OrdA`. This is about this one tape; it is no program for a class.

* **`seven_name`**: the name `(0, cut 6, then call 0 five times)` denotes its rank. The moves end at `twinT`, another tape with 7 rows and the same rank,
  in `OrdA` (`twin_spec`). `seven_isName`: the same in the plain form of `MainQuestion`.
* **Why outside.** `sevenT` is the self-power of the block `cubeU` (rank ω³). The *tape* over `cubeU` is in `OrdA`, because a call by rule 5 leads to a block of
  the class; but `cubeU` itself is no *block* of `OrdA` (`cube_only_tape`), and self-powers are formed from blocks only.
* **`seven_down`**: rule 5 leads from `sevenT` in two steps to a tape with 9 rows under rule 4; all three are outside `OrdA`. In the last one the unread row
  (4,5,6,7) of the left factor is still there: here both calls leave the first six rows as they are.

Used: `sevenT_spec`, `cubeU_block` (`OpsReachEx`), all ours; nothing of Gemini or Dot.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
namespace Count

/-! ## The name -/

/-- The rows after the stem of another tape of the same rank, reached from the chain. -/
def twinU : Pat := [([0,1,2,3,4,5],3),([3,4,5,6],1),([0,1,2,4,6,7],3),([0,1,2,4,7,8],3)]
def twinT : Pat := stem ++ twinU
/-- Cut 6, then five times call 0, from the first tape of the chain. -/
def sevenN : CutAddr := (0,[.cut 6,.call 0,.call 0,.call 0,.call 0,.call 0])

theorem twin_walk : cwalk (family epsStep 0) sevenN.2 = some twinT := by decide +kernel
theorem twin_block : Block twinU ((ω:O)^(ω:O)^(3:O)) := by
  have h := rank_run (U:=twinU) (t:=.pw (.pw .z (.pw .z (.pw .z .z))) .z) (by decide +kernel)
  have e : (Wide.Tm.pw (.pw .z (.pw .z (.pw .z .z))) .z).val = (ω:O)^(3:O) := by
    have : (1:O)+(1+1) = 3 := by norm_num
    simp only [Wide.Tm.val,opow_zero,add_zero,this]
  rwa [e] at h

/-- **A name of the rank of `sevenT`.** -/
theorem seven_name : HasRankRaw sevenT ((ω:O)^(ω:O)^(3:O)) ∧ denotesE epsStep sevenN ((ω:O)^(ω:O)^(3:O)) :=
  ⟨sevenT_spec.2.2.2.1,twinT,twin_walk,twin_block.rank⟩
/-- The same in the plain form of the main question. -/
theorem seven_isName {x : O} (h : HasRankRaw sevenT x) : Plain.PlainMain.IsName (Plain.PlainMain.ofAddr sevenN) x := by
  rw [Plain.PlainMain.isName_of,hasRankRaw_unique h seven_name.1]
  exact seven_name.2
/-- The tape at the end of the name: as many rows, the same rank, in `OrdA`, and not `sevenT`. -/
theorem twin_spec : twinT.length = 7 ∧ HasRankRaw twinT ((ω:O)^(ω:O)^(3:O)) ∧ Wide.OrdA twinT ∧ twinT ≠ sevenT :=
  ⟨rfl,twin_block.rank,inA_yes (k:=8) (by decide +kernel),by decide⟩

/-! ## Why `sevenT` is outside -/

/-- **The tape over `cubeU` is in the class, but `cubeU` is no block of the class**, though it is a block of rank ω³. -/
theorem cube_only_tape : Wide.OrdA (stem++cubeU) ∧ ¬ Wide.BlkA cubeU ∧ Block cubeU ((ω:O)^(3:O)) ∧ sevenT = stem ++ Calc.ready cubeU :=
  ⟨inA_yes (k:=8) (by decide +kernel),fun h => sevenT_spec.2.2.2.2 (Wide.BlkA.ordA (BlkG.self h (by decide))),cubeU_block,by decide⟩

/-- The tapes to which rule 5 leads from `sevenT`. -/
def seven1 : Pat := stem ++ (cubeU ++ [([0,1,2,4,7,8],3),([0,1,2,4,8,9],3),([7,8,9,10],1)])
def seven2 : Pat := stem ++ (cubeU ++ [([0,1,2,4,7,8],3),([0,1,2,4,8,9],3),([0,1,2,4,9,10],3)])
/-- **The way down to the first tape under rule 4 stays outside.** -/
theorem seven_down : (Raw.case sevenT = .M ∧ M sevenT = some seven1) ∧ (Raw.case seven1 = .M ∧ M seven1 = some seven2) ∧ Raw.case seven2 = .limit ∧
    ¬ Wide.OrdA seven1 ∧ ¬ Wide.OrdA seven2 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,inA_none (k:=8) (by decide +kernel),inA_none (k:=8) (by decide +kernel)⟩

#print axioms seven_name
#print axioms seven_isName
#print axioms twin_spec
#print axioms cube_only_tape
#print axioms seven_down
end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
