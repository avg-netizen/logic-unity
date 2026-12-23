import LogicUnity.CrossRepo.RoadCrossRootWqoVwide
import LogicUnity.CrossRepo.RoadCrossRootWqoEex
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
def noN (k : ℕ) : NONote := NONote.ofNat k
def omN : NONote := ⟨.oadd 1 1 0,by decide⟩
def cn0 : List Cnf := [[],[(none,oneN)],[(none,oneN),(none,oneN)],[(none,noN 2)]]
mutual
partial def szE : Expr → ℕ
  | .seed => 1
  | .move _ u v s => 1+szE u+szE v+szS s
partial def szS : Cnf → ℕ
  | [] => 0
  | (none,e)::t => 1+szS t
  | (some u,e)::t => 1+szE u+szS t
end
partial def exprs (es : List Expr) (cs : List Cnf) : List Expr := (List.range 2).flatMap fun i => es.flatMap fun u => es.flatMap fun v => cs.map fun s => .move i u v s
def es0 : List Expr := [.seed]
def good (D : Desc) : Bool := Tool.okD D && attB D
def withE (es : List Expr) : List Cnf := cn0 ++ es.flatMap fun u => [[(some u,0)],[(some u,0),(none,oneN)],[(some u,oneN)],[(some u,0),(some u,0)]]
def es1 : List Expr := es0 ++ (exprs es0 (withE es0)).filter fun u => good (pureD u)
def es2 : List Expr := es1 ++ ((exprs es1 (withE (es1.take 6))).filter fun u => good (pureD u) && szE u ≤ 9)
def lows : List Desc := [.low 0,.low oneN,.low (noN 2),.low omN,.low ⟨.oadd 1 1 (.oadd 0 1 0),by decide⟩]
def descs (es : List Expr) : List Desc := lows ++ (es.flatMap fun u => ([[(some u,0)],[(some u,0),(none,oneN)],[(some u,0),(some u,0)],[(some u,oneN)]] : List Cnf).map Desc.idx).filter good
def ixL (D E : Desc) : Bool := (treeW D).le (treeW E)
def ptL (D E : Desc) : Bool := Wide.At.le (Wide.ofD D) (Wide.ofD E)
partial def sE : Expr → String
  | .seed => "C"
  | .move i u v s => s!"S{i}({sE u},{sE v},[{String.intercalate "+" (s.map fun d => (match d.1 with | none => "" | some w => sE w)++"."++toString (repr d.2.1))}])"
def sD : Desc → String
  | .low f => s!"low {repr f.1}"
  | .idx s => s!"e[{String.intercalate "+" (s.map fun d => (match d.1 with | none => "" | some w => sE w)++"."++toString (repr d.2.1))}]"
def dedup (L : List Expr) : List Expr := (L.foldl (fun (a : List (String × Expr)) u => if a.any (·.1 == sE u) then a else (sE u,u)::a) []).reverse.map (·.2)
/-- points without a number, nested -/
def ex0 : List Expr := [.seed]
def ex1 : List Expr := ex0 ++ (exprs ex0 [[]]).filter fun u => good (pureD u)
def ex2 : List Expr := dedup (ex1 ++ (exprs ex1 [[]]).filter fun u => good (pureD u))
def ex3 : List Expr := dedup (ex2 ++ (exprs ex2 [[],[(none,oneN)]]).filter fun u => good (pureD u))
def run2 (L : List Expr) : IO Unit := do
  let T := L.map fun u => (u,treeE u,Wide.ofEx u)
  let mut a := 0; let mut c := 0; let mut ps := #[]
  for (u,s,x) in T do
    for (v,t,y) in T do
      let p := Tr.le s t; let q := Wide.At.le x y
      if p && q then a := a+1
      if p && !q then ps := ps.push (u,v)
      if q && !p then c := c+1
  IO.println s!"{L.length} expressions, both {a}, only tree {ps.size}, only point {c}"
  for (D,E) in ps.toList.take 20 do IO.println s!"T: {sE D}  <=  {sE E}"
#eval (ex1.length,ex2.length)
#eval run2 ex2
#eval run2 (dedup es1)
#eval run2 (ex3.take 60)
#eval run2 ((dedup es2).take 60)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
