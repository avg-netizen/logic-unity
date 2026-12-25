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
#eval rep selfTwice
#eval rep selfTimes
#eval rep (stem ++ two)
end LogicUnity.CrossRepo.RoadCrossRoot.WqoE
