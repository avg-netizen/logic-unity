import LogicUnity.CrossRepo.RoadCrossRootOverEx

/-!
# CROSS-ROOT: pointers into a nested closed row, examples

`every_nest`: a row that points to any cut of a closed word at the end of the last closed word, over
any described base, is in the recursive class.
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

theorem every_nest {B : Tr} {D : Desc} (hB : B.desc = some D) (a b c : Wd) (ha : a.FineW) (hb : b.FineW)
    (hc : c.FineW) : TreeBase (B.rows ++ nestS a.den b.den c.den (slot B.rows)) := by
  have t := every_row (o:=.opn) hB (.nst .eps a b c) (.inr rfl) ⟨⟨ha,hb⟩,hc⟩
  rwa [Wd.den,opRows] at t

def nstT : Tr := .row .opn sd ins1 (.nst ins1 (.one ins1) (.one ins0) (.one ins1))
/-- The row as a piece of a closed word. -/
def nstL : Tr := .row .cls sd ins1 (.cat (.nst ins1 (.one ins1) (.one ins0) (.one ins0)) (.one ins1))

theorem nst_desc : nstT.desc.isSome = true ∧ nstL.desc.isSome = true := by decide +kernel

/-- The same rank as the tower of pointers after the word. -/
def nstO : Tr := .row .opn sd ins1 (.ovr ins1 (.cat (.cat (.one ins1) (.one ins0)) (.one ins1)) towX 3)
theorem nst_same : (nstT.desc.bind fun D => nstO.desc.map (cmpG D)) = some .eq := by decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
