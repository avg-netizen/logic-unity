import LogicUnity.CrossRepo.DotCrossRootLowCutContext
import LogicUnity.CrossRepo.DotCrossRootWideSumDecomp
import LogicUnity.CrossRepo.DotCrossRootWideSeamRun
import R1Calculator.Ordinal
import LogicUnity.CrossRepo.DotCrossRootZetaNames
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootLowCutCounterexample
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose RoadCrossRoot.Joint
open DotCrossRootWideSeam DotCrossRootWideSum DotCrossRootWideSumCompiler DotCrossRootJunkWord
open DotCrossRootIterEpsLibrary DotCrossRootZetaNames
open scoped Ordinal
private abbrev O := Ordinal.{0}


def pre : Pat := [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2), ([0,1,2,4,5],2)]
def copiedTape : Pat := [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2), ([0,1,2,4,5],2), ([3,5,6],1), ([3,5,6,7],1)]
def P0 : Pat := [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2), ([0,1,2,4,5],2), ([0,1,3,5,6],2)]
def P1 : Pat := [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2), ([0,1,2,4,5],2), ([3,5,6],1), ([3,5,6,7],1)]
def P2 : Pat := [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2), ([0,1,2,4,5],2), ([3,5,6],1), ([5,6,7],1)]
def P3 : Pat := [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2), ([0,1,2,4,5],2), ([3,5,6],1), ([3,6,7],1)]
def P4 : Pat := [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2), ([0,1,2,4,5],2), ([3,5,6],1), ([0,1,2,6,7],2), ([0,1,2,7,8],2), ([6,8,9],1)]
def P5 : Pat := [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2), ([0,1,2,4,5],2), ([3,5,6],1), ([0,1,2,6,7],2), ([0,1,2,7,8],2), ([0,1,2,8,9],2), ([0,1,2,9,10],2)]
def P6 : Pat := [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2), ([0,1,2,4,5],2), ([3,5,6],1), ([0,1,2,6,7],2), ([0,1,2,7,8],2), ([0,1,2,8,9],2)]
def P7 : Pat := [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2), ([0,1,2,4,5],2), ([3,5,6],1), ([0,1,2,6,7],2), ([0,1,2,7,8],2)]
def P8 : Pat := [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2), ([0,1,2,4,5],2), ([3,5,6],1), ([0,1,2,6,7],2)]
def P9 : Pat := [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2), ([0,1,2,4,5],2), ([3,5,6],1)]
def P10 : Pat := [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2), ([0,1,2,4,5],2), ([0,1,2,5,6],2), ([0,1,2,6,7],2)]
theorem prefix_valid : Valid pre := valid_iff_syntax.mpr (by decide)
theorem actual_valid : Valid P0 := valid_iff_syntax.mpr (by decide)
theorem prefix_stable : canonical pre=pre := by decide
theorem prefix_eq : P0.dropLast=pre := by decide
theorem low_cut : cutLo (P0.getLastD ([],0))=1 := by decide
theorem prefix_rank : HasRankRaw pre (2:O) := by
  have cr : Clear pre := (noMOK_iff _ prefix_valid).mp (by decide)
  have hr := rawNote_exact prefix_valid cr
  have e : rawNote pre=NONote.ofNat 2 := by decide
  rw [e] at hr
  simpa only [show (NONote.ofNat 2).repr=(2:O) by change (ONote.ofNat 2).repr=(2:O);exact ONote.repr_ofNat 2] using hr
theorem last_rank : HasRankRaw P10 (4:O) := by
  have v : Valid P10 := valid_iff_syntax.mpr (by decide)
  have cr := (noMOK_iff _ v).mp (by decide)
  have hr := rawNote_exact v cr
  have e : rawNote P10=NONote.ofNat 4 := by decide
  rw [e] at hr
  simpa only [show (NONote.ofNat 4).repr=(4:O) by change (ONote.ofNat 4).repr=(4:O);exact ONote.repr_ofNat 4] using hr
theorem step_rank_9 : HasRankRaw P9 (4:O) := .trans (by decide) (by decide) last_rank
theorem step_rank_8 : HasRankRaw P8 (5:O) := by
  rw [show (5:O)=(4:O)+1 by exact (Nat.cast_succ (R:=O) 4)]
  exact .succ (by decide) step_rank_9
theorem step_rank_7 : HasRankRaw P7 (6:O) := by
  rw [show (6:O)=(5:O)+1 by exact (Nat.cast_succ (R:=O) 5)]
  exact .succ (by decide) step_rank_8
theorem step_rank_6 : HasRankRaw P6 (7:O) := by
  rw [show (7:O)=(6:O)+1 by exact (Nat.cast_succ (R:=O) 6)]
  exact .succ (by decide) step_rank_7
theorem step_rank_5 : HasRankRaw P5 (8:O) := by
  rw [show (8:O)=(7:O)+1 by exact (Nat.cast_succ (R:=O) 7)]
  exact .succ (by decide) step_rank_6
theorem step_rank_4 : HasRankRaw P4 (8:O) := .trans (by decide) (by decide) step_rank_5
theorem step_rank_3 : HasRankRaw P3 (8:O) := .trans (by decide) (by decide) step_rank_4
theorem step_rank_2 : HasRankRaw P2 (8:O) := .trans (by decide) (by decide) step_rank_3
theorem step_rank_1 : HasRankRaw P1 (8:O) := .trans (by decide) (by decide) step_rank_2
theorem step_rank_0 : HasRankRaw P0 (8:O) := .trans (by decide) (by decide) step_rank_1
theorem finite2_endpoint : R1Calculator.endpoint (NONote.ofNat 2).val=(NONote.ofNat 2).val := by decide
theorem finite2_reject3 : R1Calculator.intervalCheck (NONote.ofNat 2) (NONote.ofNat 3)=false := by decide
theorem finite8_endpoint : R1Calculator.endpoint (NONote.ofNat 8).val=(NONote.ofNat 8).val := by decide
theorem finite8_reject9 : R1Calculator.intervalCheck (NONote.ofNat 8) (NONote.ofNat 9)=false := by decide
theorem copy_actual : copied P0=some copiedTape := by decide
theorem image_all_high : ∀ r∈copiedTape.drop pre.length, High r.1 := by
  intro r hr
  have q : r=([3,5,6],1) ∨ r=([3,5,6,7],1) := by simpa [copiedTape,pre] using hr
  rcases q with rfl|rfl <;> intro x hx <;> simp at hx <;> rcases hx with rfl|rfl|rfl|rfl <;> decide
theorem copy_gain : HasRankRaw P0 (8:O) ∧ HasRankRaw (canonical P0.dropLast) (2:O) := by
  rw [prefix_eq,prefix_stable]
  exact ⟨step_rank_0,prefix_rank⟩
#print axioms copy_actual
#print axioms image_all_high
#print axioms copy_gain
#print axioms step_rank_0
#print axioms prefix_rank
#print axioms finite2_endpoint
#print axioms finite8_endpoint
end LogicUnity.CrossRepo.DotCrossRootLowCutCounterexample
