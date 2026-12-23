import PureTree
import TreeEx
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
def lowT : Tr := .leaf ([nodeRow 3 4] ++ epsStep 5) 5
def par1 : Tr := .row .cls sd ins1 (.one ins1)
def par2 : Tr := .row .cls par1 ins1 (.one ins1)
def topS : Sp := .ins 1 par2 sd
def lowS1 : Sp := .ins 0 par1 sd
def holeW : Wd := .cat (.one .eps) (.nst topS (.one topS) (.one lowS1) (.one ins1))
def holeT : Tr := .row .opn sd topS holeW












example : describe (epsStep 5) (stem ++ holeT.rows) = none := by decide +kernel
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
