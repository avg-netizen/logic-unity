import LogicUnity.CrossRepo.RoadCrossRootWriteTape

/-!
# CROSS-ROOT: letters over whole words, examples

`every_over`: any small letter over any word of described steps, closed by any of the three rows, is
in the recursive class, and so is the row `U ++ W` with the letter alone.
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

/-- **A word with any small letter over a described base is in the class.** -/
theorem every_over {B : Tr} {D : Desc} (hB : B.desc = some D) (e : Wd) (h : e.FineW) {X : Pat} {n : ℕ} {f : NONote}
    (hX : smallG n X = some f) (f0 : f ≠ 0) :
    TreeBase (B.rows ++ Product.placed e.den X (slot B.rows)) := by
  have t := every_row (o:=.opn) hB (.ovr .eps e X n) (.inr rfl) ⟨⟨f,hX,f0⟩,h⟩
  rwa [Wd.den,opRows] at t

/-- Three rows in a tower: the last one points to the closing in the middle. -/
def towX : Pat := [nodeRow 3 4,nodeRow 4 5,nodeRow 5 6]
/-- Two rows that point to the first closing. -/
def sqX : Pat := [nodeRow 3 4,nodeRow 4 5,nodeRow 4 6]

theorem tow_small : (smallG 3 towX).isSome = true ∧ smallG 3 towX ≠ some 0 := by decide +kernel
theorem sq_small : (smallG 3 sqX).isSome = true ∧ smallG 3 sqX ≠ some 0 := by decide +kernel

theorem over_small {B : Tr} {D : Desc} (hB : B.desc = some D) (e : Wd) (h : e.FineW) {X : Pat} {n : ℕ}
    (hX : (smallG n X).isSome = true ∧ smallG n X ≠ some 0) :
    TreeBase (B.rows ++ Product.placed e.den X (slot B.rows)) := by
  obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp hX.1
  exact every_over hB e h hf fun q => hX.2 (q ▸ hf)

def overA : Wd := .cat (.one ins0) (.one ins1)
def overT : Tr := .row .opn sd ins1 (.ovr ins1 overA towX 3)
def overL : Tr := .row .cls sd ins1 (.cat (.ovr ins1 overA sqX 3) (.one ins1))

theorem over_desc : overT.desc.isSome = true ∧ overL.desc.isSome = true := by decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
