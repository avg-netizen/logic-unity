import LeafLong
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
open RawIsolatedProduct RawFrozenSuffixCopy
def tapes : List Pat := [[([0, 1, 2],1),([0, 1, 2, 3],1),([0, 3, 4],1),([0, 1, 2, 3, 4, 5],3)],[([0, 1, 2],1),([0, 1, 2, 3],1),([1, 3, 4],1),([0, 1, 2, 3, 4, 5],3)],[([0, 1, 2],1),([0, 1, 2, 3],1),([2, 3, 4],1),([0, 1, 2, 3, 4, 5],3)],[([0, 1, 2],1),([0, 1, 2, 3],1),([0, 1, 3, 4],1),([0, 1, 2, 3, 4, 5],3)],[([0, 1, 2],1),([0, 1, 2, 3],1),([0, 2, 3, 4],1),([0, 1, 2, 3, 4, 5],3)],[([0, 1, 2],1),([0, 1, 2, 3],1),([1, 2, 3, 4],1),([0, 1, 2, 3, 4, 5],3)],[([0, 1, 2],1),([0, 1, 2, 3],1),([0, 1, 2, 3, 4],2),([2, 3, 4, 5],1)],[([0, 1, 2],1),([0, 1, 2, 3],1),([0, 1, 2, 3, 4],2),([0, 1, 2, 3, 4, 5],3)],[([0, 1, 2],1),([0, 1, 2, 3],1),([0, 1, 2, 3, 4],2),([0, 1, 2, 3, 4, 5],2)]]
#eval OmegaLinedSeeds.patternSyntax (omegaPointer [([2,3,4],1)])
#eval (omegaPointer [([2,3,4],1)])
#eval show IO Unit from do
  for P in tapes do
    let t ← IO.monoMsNow
    let r := (List.range 8).findSome? fun i => askF (2^i) P
    IO.eprintln s!"{P} {match r with | some (some _) => "yes" | some none => "no" | none => "out"}"
    let u ← IO.monoMsNow
    IO.eprintln s!"  {u-t} ms"
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
