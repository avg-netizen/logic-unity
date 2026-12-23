import LogicUnity.CrossRepo.RoadCrossRootWqoXlow
import LogicUnity.CrossRepo.RoadCrossRootTool
/-!
# CROSS-ROOT: the test for `OrdC` with the quick readers

`leafCF`: the leaf test of `OrdC` with the readers of the command-line tool. **`leafCF_eq`**: it is `leafC`.
**`leaf_out`**: it says no if the tests for uncomposed blocks say no and the rows have no shape of a product or a power (`shapeB`).
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer)
namespace Wide

def leafBF (U : Pat) : Bool := (Tool.fastD U).isSome || (Tool.asmIR U).isSome || (Tool.gapR Tool.reader U).isSome ||
  (U.all formOK && (endF (tapeFuel (stem++U).length) (stem++U)).isSome)
theorem leafBF_eq : leafBF = leafCB := by
  funext U
  rw [leafBF,leafCB,Tool.fastD_eq,Tool.asmIR_eq,Tool.gapR_eq,endF_eq]
def leafCF (P : Pat) : Bool := Tool.leafKR Tool.reader P || (decide (P = stem ++ P.drop 3) && blkCB leafBF ((P.drop 3).length+1) (P.drop 3))
theorem leafCF_eq : leafCF = leafC := by
  funext P
  rw [leafCF,leafC,Tool.leafKR_eq,leafBF_eq]; rfl

/-! ## A refutation from few tests -/

/-- `U` has the shape of a self-power, a product or a power, with two parts that are not empty. -/
def shapeB (U : Pat) : Bool := decide (U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast) ||
  (List.range U.length).any fun i => decide (0 < i ∧ i < U.length) &&
    (decide (U = product (U.take i) (unlayer 0 i (U.drop i))) || decide (U = layer 1 (U.take i) (unlayer 1 i (U.drop i))))

theorem blk_shape {lf : Pat → Bool} {U : Pat} {k : ℕ} (h : lf U = false) (s : shapeB U = false) : blkCB lf (k+1) U = false := by
  unfold shapeB at s
  obtain ⟨s1,s2⟩ := Bool.or_eq_false_iff.mp s
  rw [blkCB,h,s1,Bool.false_and,Bool.false_or,Bool.false_or]
  refine Bool.eq_false_iff.mpr fun q => ?_
  obtain ⟨i,m,q⟩ := List.any_eq_true.mp q
  have t := List.any_eq_false.mp s2 i m
  unfold cutC at q
  simp only [Bool.and_eq_true,Bool.or_eq_true] at q t
  exact t ⟨q.1.1,q.2.imp And.left And.left⟩

theorem leaf_out {U : Pat} (n : (LogicUnity.CrossRepo.DotCrossRootJunkWord.noteFor (stem++U)).isSome = false) (d : (Tool.fastD U).isSome = false)
    (a : (Tool.asmIR U).isSome = false) (g : (Tool.gapR Tool.reader U).isSome = false)
    (e : (endF (tapeFuel (stem++U).length) (stem++U)).isSome = false) (s : shapeB U = false) : leafCF (stem++U) = false := by
  have q : (stem++U).drop 3 = U := rfl
  have d' : Tool.reader.run U = none := Option.not_isSome_iff_eq_none.mp (by rw [show Tool.reader.run U = Tool.fastD U from rfl,d]; exact Bool.false_ne_true)
  have a' : (expoP (rowsFuel U.length) U).1 = none := by
    rw [Tool.asmIR,Option.isSome_map] at a
    exact Option.not_isSome_iff_eq_none.mp (by rw [a]; exact Bool.false_ne_true)
  have n' : LogicUnity.CrossRepo.DotCrossRootJunkWord.noteFor (stem++U) = none := Option.not_isSome_iff_eq_none.mp (by rw [n]; exact Bool.false_ne_true)
  have r : Tool.leafR Tool.reader (stem++U) = none := by
    rw [Tool.leafR,n',q,if_pos rfl,d',a']; rfl
  have b : leafBF U = false := by rw [leafBF,d,a,g,e,Bool.and_false]; rfl
  rw [leafCF,Tool.leafKR,e,r,q,g,blk_shape b s]
  simp

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
