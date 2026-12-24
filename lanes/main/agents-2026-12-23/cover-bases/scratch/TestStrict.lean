import RoadMixedRecogCan
set_option autoImplicit false
namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
def S : Mixed := .seed
def one (K : Mixed) (w : List ℕ) : Mixed := .move S S 1 (fun _ => K) w
def two (K L : Mixed) (w : List ℕ) : Mixed := .move S S 2 (fun i => if i = 0 then K else L) w
def base : List Mixed := [S, one S [0], one S [0,1], one S [0,0], one S [0,1,1], one S [0,1,2], .raise (one S [0]), .move (one S []) S 0 Fin.elim0 [], .move S (one S []) 0 Fin.elim0 []]
def cand : List Mixed := base ++ (base.flatMap fun K => [one K [0], one K [0,1], one K [0,1,1], one K [0,1,2], one K [0,0], one K [0,1,0], one K [0,0,2]]) ++ (base.flatMap fun K => base.flatMap fun L => [two K L [0,1], two K L [0,2,1], two K L [0,1,3]]) ++
  ((base.map fun K => one K [0,1]).flatMap fun K => [one K [0], one K [0,1], one K [0,1,1]])
def tps : List (Mixed × Pat) := ((cand.map fun p => canonical p).map fun p => (p, tp p))
def dd : List (Mixed × Pat) := tps.foldl (fun l x => if l.any (fun y => decide (y.2 = x.2)) then l else l ++ [x]) []
#eval dd.length
#eval let L := dd.map fun x => (x.2, MixedRows.read x.2, readS x.2); (L.all fun x => decide (pl x.2.2 = x.2.1), (L.map fun a => (L.filter fun b => MixedRows.rcovB a.1 b.1).length).sum, (L.map fun a => (L.filter fun b => covB a.2.2 b.2.2).length).sum,
  ((L.zipIdx.flatMap fun a => (L.zipIdx.filter fun b => MixedRows.rcovB a.1.1 b.1.1 && !covB a.1.2.2 b.1.2.2).map fun b => (a.1.1.length + b.1.1.length, a.2, b.2)).mergeSort fun x y => x.1 ≤ y.1).take 6)
end LogicUnity.CrossRepo.MixedRecog
