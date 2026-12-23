import LogicUnity.CrossRepo.RoadCrossRootFastRead
import LogicUnity.CrossRepo.RoadCrossRootWqoPick
import LogicUnity.CrossRepo.RoadCrossRootUniqTotal

/-!
# CROSS-ROOT: the tools over the reader with a memory

`cmpFast`, `covR`, `canonR`, `pickR`: the texts of `cmpT`, `cov`, `canonF`, `pickTr` with `readD` in place of `descT`. They are equal, so every
theorem carries over. `pickR` is quick only for the answer "no": on a tape of the class it still searches as `pickTr` does.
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
theorem readD_fun : readD = descT := funext readD_eq

/-- Compare two tapes by their descriptions. -/
def cmpFast (U V : Pat) : Option Ordering := (readD U).bind fun D => (readD V).map fun E => cmpG D E
theorem cmpFast_eq (U V : Pat) : cmpFast U V = cmpT U V := by rw [cmpFast,cmpT,readD_eq,readD_eq]

/-- The covering of tapes. -/
def covR (U V : Pat) : Bool := match readD U, readD V with
  | some D, some E => (treeW D).le (treeW E)
  | _, _ => false
theorem covR_eq (U V : Pat) : covR U V = cov U V := by
  have h : ∀ f : Pat → Option Desc, f = descT → (match f U, f V with
      | some D, some E => (treeW D).le (treeW E)
      | _, _ => false) = cov U V := by
    rintro _ rfl; rfl
  exact h _ readD_fun

/-- The canonical tape. -/
def canonR (P : Pat) : Option Pat := if P = stem ++ P.drop 3 then (readD (P.drop 3)).map fun D => stem ++ tapeW D else none
theorem canonR_eq (P : Pat) : canonR P = canonF P := by
  have h : ∀ f : Pat → Option Desc, f = descT → (if P = stem ++ P.drop 3 then (f (P.drop 3)).map fun D => stem ++ tapeW D else none) = canonF P := by
    rintro _ rfl; rfl
  exact h _ readD_fun

/-- The chosen tree. -/
def pickR (U : Pat) : Option Tr := if (readD U).isSome = true then pickTr U else none
theorem pickR_eq (U : Pat) : pickR U = pickTr U := by
  unfold pickR
  split
  · rfl
  next h =>
    rw [readD_class,← pickTr_iff,Bool.not_eq_true,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at h
    exact h.symm

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
