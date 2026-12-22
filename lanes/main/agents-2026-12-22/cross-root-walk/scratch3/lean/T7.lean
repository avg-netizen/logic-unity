import LogicUnity.CrossRepo.RoadCrossRootWalkAll
import LogicUnity.CrossRepo.RoadCrossRootWalkLimitRun
namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
def stepStr : Step → String
  | .call i => ".call " ++ toString i
  | .cut k => ".cut " ++ toString k
def lst (ms : List Step) : String := "[" ++ ",".intercalate (ms.map stepStr) ++ "]"
def leastF (p : ℕ → Bool) (lo hi : ℕ) : Option ℕ := ((List.range hi).drop lo).find? p
def closeW (M : Mixed) (e : SegE (Option Src)) : Pat :=
  stem ++ closeAt (M.rows epsStep) (e.den (advAtoms (gStep .seed .seed) LX) (slot (M.rows epsStep)))
def show4 (name : String) (P : Pat) (lo hi : ℕ) : String :=
  match leastF (fun f => (allWR P f).isSome) lo hi with
  | none => name ++ ": rows " ++ toString P.length ++ ": no result for fuel in [" ++ toString lo ++ "," ++ toString hi ++ ")"
  | some f =>
    let k := (allWR P f).getD (9,[])
    name ++ ": rows " ++ toString P.length ++ " least fuel " ++ toString f ++ " root " ++ toString k.1
      ++ " steps " ++ toString k.2.length ++ " = twinWalk " ++ toString (decide (k.2 = twinWalk))
      ++ " = letterBaseWalk " ++ toString (decide (k.2 = letterBaseWalk)) ++ "\n  " ++ lst k.2
#eval IO.println ("codes: letter atom " ++ toString (Nat.pair 0 (Nat.pair 0 (wCode (.atom (some .seed)))))
  ++ ", step·letter " ++ toString (Nat.pair 0 (Nat.pair 0 (wCode (.cat (.atom none) (.atom (some .seed))))))
  ++ ", cap(step) " ++ toString (Nat.pair 0 (Nat.pair 0 (wCode (.cap (.atom none)))))
  ++ ", cap(cap(step)) " ++ toString (Nat.pair 0 (Nat.pair 0 (wCode (.cap (.cap (.atom none)))))))
#eval IO.println (show4 "missed by allWR" (closeW first (.atom none)) 20 40)
#eval IO.println (show4 "letter base, step" (closeW letterSrc (.atom none)) 20 50)
#eval IO.println (show4 "raise base, step" (closeW (.raise first) (.atom none)) 20 60)
#eval IO.println (show4 "first base, one index letter" (closeW first (.atom (some .seed))) 257 262)
#eval IO.println (show4 "raise base, cap(step)" (closeW (.raise first) (.cap (.atom none))) 124 128)
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
