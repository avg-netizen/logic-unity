import GenOrd
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
/-- `n+1` copies. -/
def smallRep (u : SmallCode) : ℕ → SmallCode → SmallCode
  | 0, v => v
  | n+1, v => smallMul u (smallRep u n v)
def smallOf : ONote → SmallCode
  | .zero => smallOne
  | .oadd e n a => smallRep (smallPow smallOmega (smallOf e)) n (smallOf a)
def smallRepL (u : SmallCode) : ℕ → SmallCode → SmallCode
  | 0, v => v
  | n+1, v => smallRepL u n (smallMul v u)
def smallOfL (v : SmallCode) : ONote → SmallCode
  | .zero => v
  | .oadd e n a => smallOfL (smallRepL (smallPow smallOmega (smallOfL smallOne e)) n v) a
def nav1 (X : Pat) (k : ℕ) := (nav k (stem++factorRows) (stem++X)).map List.length
def w : NONote := omegaNote
def n1 := NONote.ofNat 1
def fs : List NONote := [0,n1,n1+n1,w,w+n1,w+n1+n1,w+w,w*w,w*w+w+n1,powN w,powN w+w,powN (w+n1),powN (powN w), powN w * w]
#eval fs.map fun f => (((smallOf f.1).2 == f : Bool),(smallOf f.1).1.length, nav1 (smallOf f.1).1 60)
#eval fs.map fun f => (((smallOfL smallOne f.1).2 == f : Bool),(smallOfL smallOne f.1).1.length, nav1 (smallOfL smallOne f.1).1 60)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
