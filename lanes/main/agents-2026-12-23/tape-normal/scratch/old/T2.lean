import WqoFine
import WqoReadEx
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
deriving instance Repr for Co
def oneT (w : Wd) : Tr := .row .cls sd ins1 w
def tt : List Tr := [sd,rowOne,rowTwo,rowThree,rowPos,rowLet,mixT,letT,oneT (.cap ins1 (.cat aW aW)),oneT (.cat (.cap ins1 aW) aW),oneT (.cat aW (.cap ins1 aW)),oneT (.cat aW aW),
  oneT (.put ins1 sd),oneT (.cat (.put ins1 sd) aW),oneT (.cap ins1 (.put ins1 sd)),oneT (.put ins1 rowOne),oneT (.cat (.put ins1 rowOne) aW)]
def cv (s t : Tr) : Bool := (s.desc.bind fun D => t.desc.map fun E => (treeW D).le (treeW E)) = some true
#eval (tt.zipIdx).flatMap fun s => ((tt.zipIdx).filter fun t => formLe s.1.rows t.1.rows).filterMap fun t => if (s.1.desc.bind fun D => t.1.desc.map fun E => cmpG D E) = some .gt then some (s.2,t.2) else none
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
