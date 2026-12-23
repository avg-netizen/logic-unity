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
def run (L : List Desc) : IO Unit := do
  let mut a := 0; let mut b := 0; let mut c := 0; let mut ps := #[]; let mut ws := #[]
  for D in L do
    for E in L do
      let x := ixL D E; let y := ptL D E
      if x && y then a := a+1
      if x && !y then b := b+1; ps := ps.push (D,E)
      if y && !x then c := c+1; ws := ws.push (D,E)
  IO.println s!"{L.length} descriptions, both {a}, only covP {b}, only covW {c}"
  for (D,E) in (ps.toList.mergeSort fun p q => (sD p.1++sD p.2).length ≤ (sD q.1++sD q.2).length).take 12 do IO.println s!"P: {sD D}  <=  {sD E}"
  for (D,E) in (ws.toList.mergeSort fun p q => (sD p.1++sD p.2).length ≤ (sD q.1++sD q.2).length).take 12 do IO.println s!"W: {sD D}  <=  {sD E}"
#eval (es1.length,es2.length)
#eval run (descs es1)
#eval run ((descs es2).take 260)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
