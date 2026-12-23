import LogicUnity.CrossRepo.RoadCrossRootPtrEx

/-!
# CROSS-ROOT: rows with interior pointers inside words

`PtrBase.tree`: the rows of `PtrRead` are in the recursive class. `deepT` closes a word that has a row
with an interior pointer as a piece and a closing over another such row as a letter.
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

/-- A row with an interior pointer at any cut is in the recursive class. -/
theorem PtrBase.tree {R : Pat} (h : PtrBase R) : TreeBase R := by
  obtain ⟨B,D,a,b,hB,fa,fb,rfl⟩ := h
  have t := every_row (o:=.opn) hB (.ptr .eps a b) (.inr rfl) ⟨fa,fb⟩
  rw [Wd.den,opRows,ptr_eq] at t
  exact t

/-- The word: a pointer row, then a step. -/
def deepA : Wd := .ptr ins1 (.one ins0) (.one ins1)
/-- A letter: a closing over a word with a smallest interior pointer inside. -/
def deepL : Tr := .row .cls sd ins1 (.cat (.inn ins0 (.one ins0)) (.one ins1))
def deepT : Tr := .row .cls sd ins1 (.cat deepA (.put ins1 deepL))

theorem deepL_desc : deepL.desc.isSome = true := by decide +kernel

theorem deepT_desc : deepT.desc.isSome = true ∨ (Tr.big .cls sd deepL ins1
    (.cat deepA (.put ins1 deepL))).desc.isSome = true := by decide +kernel

theorem deepT_in : TreeBase deepT.rows := by
  rcases deepT_desc with h|h
  · exact ⟨_,rfl,h⟩
  · exact ⟨_,rfl,h⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
