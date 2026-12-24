import LogicUnity.CrossRepo.RoadCrossRootWqoEOrd
import LogicUnity.CrossRepo.RoadCrossRootOutsideFour
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.WqoE LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone
open LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Words LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
namespace LogicUnity.CrossRepo.RoadCrossRoot.WqoE
def shA : ATree → String
  | .leaf (.wide _) => "w" | .leaf (.gap _) => "g" | .leaf (.cone _) => "c"
  | .mul u v => s!"(mul {shA u} {shA v})" | .pow u v => s!"(pow {shA u} {shA v})" | .self u => s!"(self {shA u})"
  | .add u v => s!"(add {shA u} {shA v})" | .times u => s!"(om {shA u})" | .back0 u => s!"(b0 {shA u})" | .back1 u => s!"(b1 {shA u})"
mutual
partial def shT : Tr → String
  | .leaf a => s!"[{shA a.1}]" | .un i t => s!"(un {i} {shT t})" | .bin _ s t => s!"(add {shT s} {shT t})" | .app t w => s!"(app {shT t} {shW w})"
partial def shS : Sr → String
  | .con _ => "self" | .ar i t => s!"ar {i} {shT t}" | .cl i w => s!"cl {i} {shW w}"
partial def shW : Wr → String
  | .nil => "." | .cons a w => s!"{shS a}; {shW w}"
end
def least {α} (f : ℕ → Option α) (n : ℕ) : Option (ℕ × α) := (List.range n).findSome? fun k => (f k).map fun a => (k,a)
def rep (P : Pat) : String := s!"{(least (fun k => parseA k P) 9).map fun p => (p.1,shA p.2)} | {(least (fun k => prsE k P) 10).map fun p => (p.1,shT p.2)}"

/-- rows with last entry i (row number i+? checked by patternSyntax) -/
def rowsAt (n : ℕ) : List (Row × ℕ) :=
  ((List.range n).sublists.map fun l => l ++ [n,n+1]).flatMap fun l => (List.range (l.length+1)).map fun k => (l,k)
def ext (P : Pat) : List Pat := ((rowsAt (P.length+1)).filter fun r => Calc.formOK r && OmegaLinedSeeds.patternSyntax (P++[r])).map fun r => P++[r]
def lev : ℕ → List Pat → List Pat
  | 0, l => l
  | n+1, l => lev n (l.flatMap ext)
def isLf : Tr → Option ATree
  | .leaf a => some a.1
  | _ => none

/-- number of unary steps to the first leaf of OrdA -/
def nu : ℕ → Pat → Option ℕ
  | 0, _ => none
  | k+1, P => if Calc.Gen.Wide.leafA P = true then some 0 else (Compose.childOf P).bind fun Q => (nu k Q).map (·+1)
def lf0 (P : Pat) : Option (ℕ × ℕ × Option ℕ) :=
  if Calc.Gen.Back.preB (P.drop 3) = true then
    match nu 9 P with
    | some 0 => some (0,0,none)
    | some (n+1) => some (1,n+1,(least (fun k => (rd k).1 (P.drop 3)) (n+4)).map (·.1))
    | none => some (2,0,(least (fun k => (rd k).1 (P.drop 3)) 5).map (·.1))
  else none
def stat (l : List Pat) : String :=
  let c := l.filterMap fun P => (lf0 P).map fun r => (P,r)
  let one := c.filter fun p => p.2.1 = 1
  let bad := one.filter fun p => match p.2.2.2 with | some k => k < p.2.2.1+2 | none => false
  s!"tapes {l.length}, blocks {c.length}, leaf {(c.filter fun p => p.2.1 = 0).length}, OrdA by steps {one.length}: {(one.map fun p => p.2.2).eraseDups}; early {bad.length} {(bad.take 5).map fun p => (p.1.drop 3,p.2)}; outside {(c.filter fun p => p.2.1 = 2).length} {((c.filter fun p => p.2.1 = 2).map fun p => p.2.2.2).eraseDups}; samples {(one.take 4).map fun p => (p.1.drop 3,p.2)}"

/-- letters: 0 self-power, 1 product with one row, 2 power with one row, 3 cap over the last word, 4 lap over the last word -/
def let1 (U : Pat) (st : ℕ) (c : ℕ) : Pat :=
  let j := slot U
  match c with
  | 0 => U ++ [BOGainMultiplication.stub j]
  | 1 => U ++ relabel 0 (j-4) OutsideFour.oneRow
  | 2 => U ++ relabel 1 (j-4) OutsideFour.oneRow
  | 3 => U ++ [nodeRow st (slot U)]
  | _ => U
def wds : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (wds n).flatMap fun w => (List.range 5).map fun c => w++[c]
/-- close over the letters since the last closing row -/
def mk (w : List ℕ) : Pat × ℕ := w.foldl (fun p c => let U := let1 p.1 p.2 c; (U,if c = 4 then slot U else p.2)) (OutsideFour.oneRow,slot OutsideFour.oneRow)
def ev (w : List ℕ) : Option (List ℕ × ℕ × Option ℕ) :=
  let U := (mk w).1
  if Calc.Gen.Back.preB U = true then
    match nu 12 (stem++U) with
    | none => none
    | some n => some (w,n,(least (fun k => (rd k).1 U) (n+3)).map (·.1))
  else none

def exv (P : Pat) : List Pat := ((rowsAt (P.length+1)).filter fun r => OmegaLinedSeeds.patternSyntax (P++[r])).map fun r => P++[r]
def lvv : ℕ → List Pat → List Pat
  | 0, l => l
  | n+1, l => lvv n (l.flatMap exv)
/-- (in OrdA with budget < 6, of these: read earlier by the reader of covE, not read at all within the bound) -/
def cmpr (l : List Pat) : String :=
  let c := l.filterMap fun P => (least (fun k => parseA k P) 6).map fun p => (P,p.1,p.2)
  let bad := c.filter fun p => (List.range (p.2.1+1)).any fun i => (prsE i p.1).isSome
  let lf := c.filter fun p => match p.2.2 with | .leaf _ => true | _ => false
  s!"tapes {l.length}, OrdA {c.length} (leaf {lf.length}), budgets {(c.map (·.2.1)).eraseDups}, early {bad.length}: {(bad.take 4).map fun p => (p.1,p.2.1)}"
#eval cmpr (lvv 1 [base])
#eval cmpr (lvv 2 [base])
end LogicUnity.CrossRepo.RoadCrossRoot.WqoE
