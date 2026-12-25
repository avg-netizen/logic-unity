import LogicUnity.CrossRepo.RoadCrossRootWqoEOrd
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.WqoE LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone
open LogicUnity.CrossRepo.BOPath.Above.Product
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
def ext (P : Pat) : List Pat := ((rowsAt (P.length+1)).filter fun r => OmegaLinedSeeds.patternSyntax (P++[r])).map fun r => P++[r]
def lev : ℕ → List Pat → List Pat
  | 0, l => l
  | n+1, l => lev n (l.flatMap ext)
def isLf : Tr → Option ATree
  | .leaf a => some a.1
  | _ => none
/-- 0: neither, 1: same leaf one budget later, 2: other; second: in OrdE only -/
def cls (P : Pat) : ℕ :=
  match least (fun k => parseA k P) 7, least (fun k => prsE k P) 8 with
  | none, none => 0
  | some (a,_), some (b,t) => if (isLf t).isSome ∧ b = a+1 then 1 else 2
  | none, some _ => 3
  | some _, none => 4
def stats (l : List Pat) : String :=
  let c := l.map fun P => (P,cls P)
  s!"{l.length}: {(List.range 5).map fun i => (c.filter fun p => p.2 = i).length}; other: {((c.filter fun p => p.2 = 2).take 4).map fun p => (p.1,rep p.1)}; E only: {((c.filter fun p => p.2 = 3).take 3).map fun p => (p.1,rep p.1)}"
#eval (rowsAt 3).length
#eval ((List.range 7).map fun n => (ext (stem.take n)).length)
#eval stats (lev 1 [base])
#eval stats (lev 2 [base])
#eval stats (lev 3 [base])
#eval stats (lev 1 [stem])
#eval stats (lev 2 [stem])
#eval stats (lev 1 [stem ++ two])
end LogicUnity.CrossRepo.RoadCrossRoot.WqoE
