import GenParse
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
def t1 : Syn := .step 1 .cls seedS seedS seedS .one
def t2 : Syn := .step 1 .cls t1 t1 seedS (.cat .one (.put t1))
def t3 : Syn := .step 0 .cls t1 cz seedS .one
def t4 : Syn := .step 2 .cls t1 seedS t1 .one
def smX : List (List ℕ × ℕ) := cutOf omegaNote.1
def t5 : Syn := .eps .cls seedS (.sm smX 40)
def t6 : Syn := .step 1 .opn t2 seedS seedS (.sm (cutOf (powN omegaNote).1) 40)
def new : List Syn := [t1,t2,t3,t4,t5,t6]
def tm (f : Unit → Bool) : IO Unit := do
  let t ← IO.monoMsNow; let b := f (); if b then IO.print "T " else IO.print "F "; let u ← IO.monoMsNow; IO.println s!"{u-t}"
#eval do for m in [3,6,9,12,15,18,20,22] do tm fun _ => (leafG 40 (cz.rows.take m)).isSome
#eval do for m in [3,6,9,12,15,18,20,22] do tm fun _ => (srcG (cz.rows.take m)).isSome
#eval do for m in [3,6,9,12,15,18,20,22] do tm fun _ => (describe (epsStep 5) (stem ++ cz.rows.take m)).isSome
#eval do for m in [3,6,9,12,15,18,20,22] do tm fun _ => (smallG 40 (cz.rows.take m)).isSome
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
