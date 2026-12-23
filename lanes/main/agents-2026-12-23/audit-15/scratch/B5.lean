import LogicUnity.CrossRepo.RoadCrossRootWqoVboth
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
namespace Wide
variable {s t c : Tm} {a : At}
mutual
/-- The embedding of terms, with `ε_0` below the seed. -/
def Tm.ll (s : Tm) : Tm → Bool
  | .z => match s with
    | .z => true
    | _ => false
  | .pw e t => (s.cuts.any fun p => Tm.ll p.1 e && Tm.ll p.2 t) || match s with
    | .pw e' t' => Tm.ll e' e && Tm.ll t' t
    | _ => false
  | .at a t => s.cuts.any fun p => At.hl p.1 a && Tm.ll p.2 t
termination_by structural t => t
/-- The term embeds in the epsilon number. -/
def At.hl (s : Tm) : At → Bool
  | .sd => match s with
    | .z => true
    | .at .sd .z => true
    | .at (.ix .z) .z => true
    | _ => false
  | .ix c => Tm.ll s c || match s with
    | .at (.ix c') .z => Tm.ll c' c
    | _ => false
  | .mv i p q c => (At.hl s p || (At.hl s q || Tm.ll s c)) || match s with
    | .at (.ix c') .z => Tm.ll c' c
    | .at (.mv i' p' q' c') .z => (decide (i' ≤ i) && At.hl (.at p' .z) p) && (At.hl (.at q' .z) q && Tm.ll c' c)
    | _ => false
termination_by structural t => t
end

end Wide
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

def dedup (L : List Desc) : List Desc := ((L.foldl (fun (a : List String × List Desc) u => if a.1.contains (sD u) then a else (sD u::a.1,u::a.2)) ([],[])).2).reverse
def run3 (name : String) (L : List Desc) : IO Unit := do
  let T := (L.map fun D => (D,treeW D,Wide.ofD D)).toArray
  let mut a := 0; let mut o := 0; let mut n := 0; let mut w := 0; let mut bad := #[]
  for (D,s,x) in T do
    for (E,t,y) in T do
      let p := Tr.le s t; let k := Wide.At.le x y; let l := Wide.At.hl (.at x .z) y
      if p then a := a+1
      if p && !k then o := o+1
      if l && !p then n := n+1
      if k && !l then w := w+1
      if p && !l then bad := bad.push (D,E)
  IO.println s!"{name}: {L.length} descriptions, tree {a}, of these not in At.le {o}, NOT IN hl {bad.size}; only hl {n}; At.le without hl {w}"
  for (D,E) in bad.toList.take 15 do IO.println s!"  BAD {sD D}  <=  {sD E}"
  (← IO.getStdout).flush
def idxs (es : List Expr) : List Desc := (es.flatMap fun u => ([[(some u,0)],[(some u,0),(none,oneN)],[(some u,oneN)]] : List Cnf).map Desc.idx).filter good
/-- points over given ones, positions and coefficients from `us` -/
def pts (us : List Expr) (cs : List Cnf) : List Expr := (exprs us cs).filter fun u => good (pureD u)
def e1 : List Expr := .seed :: pts [.seed] [[]]
def c1 : Expr := .move 0 .seed .seed []
def c2 : Expr := .move 1 .seed .seed []
def tm (name : String) (f : Unit → IO Unit) : IO Unit := do
  let a ← IO.monoMsNow; f (); let b ← IO.monoMsNow; IO.println s!"   [{name}: {b-a} ms]"
def pC : List Desc := dedup ((pts [.seed,c1] [[]]).map pureD)
#eval tm "list" fun _ => IO.println s!"{pC.map sD}"
#eval tm "C small" fun _ => run3 "C small" pC
def pD : List Desc := dedup ((pts [.seed,c1] [[],[(none,oneN)]]).map pureD)
#eval tm "D small" fun _ => run3 "D small" pD
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
