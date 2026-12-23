import WriteTape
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
variable {D : Desc} {c : Cnf}
def showE : Expr → ℕ → String
 | _, 0 => "?"
 | .seed, _ => "S"
 | .move i u v s, n+1 => s!"(m{i} {showE u n} {showE v n} [" ++ String.join (s.map fun d => (match d.1 with | none => "_" | some w => showE w n) ++ "," ++ (if d.2.1 = 0 then "0" else "+") ++ ";") ++ "])"
#eval showE (form (Src.mv .seed .seed).term) 10
#eval (Src.mv .seed .seed).lv4
def E0 : Expr := .move 0 .seed .seed []
#eval (tapeD (pureD E0)).length
#eval tapeD (pureD E0)
#eval Src.im4 epsStep (Src.mv .seed .seed)
#eval (treeF 3 (tapeD (pureD E0))).isSome
#eval blkE E0
#print treeF
#check @first_legal
