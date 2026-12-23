import WqoNormal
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
#print axioms Tr.nf_tape
#print axioms work_le
#print axioms nf_rows
deriving instance Repr for Co
mutual
def Fm.sz : Fm → String
  | .lit U => s!"lit{U.length}"
  | .stub V => s!"stub({V.sz})"
  | .row B c ps ls => s!"row({B.sz}, |c|={(c.den (slot B.rows)).length}, steps[{ps.sz}], blocks[{ls.sz}])"
def Fms.sz : Fms → String
  | .nil => ""
  | .eps t => "e " ++ Fms.sz t
  | .ins i P Q t => s!"i{i}({P.sz};{Q.sz}) " ++ Fms.sz t
  | .lt X t => s!"{X.sz} " ++ Fms.sz t
end
#eval ([rowOne,rowTwo,rowThree,rowPos,rowLet,lowT,mixT,letT,nestT,bigT,Tr.stub rowTwo] : List Tr).map fun s => (s.rows.length,(nfT s.rows).sz,work s.rows)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
