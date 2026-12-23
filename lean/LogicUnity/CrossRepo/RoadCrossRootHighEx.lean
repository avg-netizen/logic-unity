import LogicUnity.CrossRepo.RoadCrossRootNestEx

/-!
# CROSS-ROOT: pointers at any depth, examples

`every_high`: `w` a word of at least `N+3` pieces; a row that closes at the starts of the first `N+2`
pieces, the last one first, and then points to the start of the rest, over any described base, is in the
recursive class. `highT`: depth three; `topT`: depth four.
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
theorem every_high {B : Tr} {D : Desc} (hB : B.desc = some D) (w : Wd) (N : ℕ) (h : N+2 ≤ w.wide)
    (hw : w.FineW) : TreeBase (B.rows ++ highS w.parts (w.tl (N+1)) N (slot B.rows)) := by
  have t := every_row (o:=.opn) hB (.hi .eps w N) (.inr rfl) ⟨h,hw⟩
  rwa [Wd.den,if_pos h,opRows] at t

/-- For each depth there is such a word. -/
def ones : ℕ → Wd
  | 0 => .one ins0
  | n+1 => .cat (.one ins1) (ones n)
theorem ones_wide : ∀ n, (ones n).wide = n
  | 0 => rfl
  | n+1 => by rw [ones,Wd.wide,ones_wide n]

def highT : Tr := .row .opn sd ins1 (.hi ins1 (ones 3) 1)
def topT : Tr := .row .opn sd ins1 (.hi ins1 (ones 4) 2)
/-- As a piece of a closed word. -/
def highL : Tr := .row .cls sd ins1 (.cat (.hi ins1 (ones 3) 1) (.one ins1))

theorem high_desc : highT.desc.isSome = true ∧ topT.desc.isSome = true ∧ highL.desc.isSome = true := by
  decide +kernel

/-- Depth two is the constructor `nst`. -/
theorem high_nst : (Wd.hi ins1 (ones 2) 0).den = (Wd.nst ins1 (.one ins1) (.one ins1) (.one ins0)).den := by
  have h : (Wd.hi ins1 (ones 2) 0).den = if 0+2 ≤ (ones 2).wide then
      highS (ones 2).parts ((ones 2).tl (0+1)) 0 else (ones 2).den := by rw [Wd.den]
  rw [h,if_pos (by rw [ones_wide]),high_zero]
  simp only [ones,Wd.parts,Wd.tl,Wd.den]

/-- The rank grows with the depth. -/
theorem high_lt : (highT.desc.bind fun D => topT.desc.map (cmpG D)) = some .lt := by decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
