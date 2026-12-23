import GenFast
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
def seedS : Syn := .leaf factorRows 0
def c1 : Syn := .step 0 .cls (.leaf (mRows epsStep) 0) seedS seedS .one
def cz : Syn := .step 0 .cls seedS seedS seedS .one
def w1 : Syn := .step 0 .cls seedS cz seedS .one
def w2 : Syn := .eps .cls seedS (.put cz)
def w3 : Syn := .step 0 .inn seedS seedS seedS (.cat .one (.cap .one))
def w4 : Syn := .step 0 .inn (.step 0 .opn seedS seedS seedS (.cap .one)) seedS seedS .one
def w5 : Syn := .step 0 .cls seedS seedS cz (.put cz)
def w6 : Syn := .eps .opn (.leaf rootZero 40) (.put cz)
def all : List Syn := [c1,cz,w1,w2,w3,w4,w5,w6]
def szs : Option CutAddr → String | none => "none" | some i => s!"root {i.1}, {i.2.length} steps"
def sh (o : Option CutAddr) := o.map fun i => (i.1, i.2.length)
#eval ((guess 40 60 w3.rows).bind Syn.desc).bind fun D => (nameC 60 D).map fun i => (reprStr i).length
#eval ((guess 40 60 w4.rows).bind Syn.desc).bind fun D => (nameC 60 D).map fun i => (reprStr i).length
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
