import LogicUnity.CrossRepo.RoadCrossRootWalkParse
import LogicUnity.CrossRepo.RoadCrossRootWalkAllRun
namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
def stepStr : Step → String
  | .call i => ".call " ++ toString i
  | .cut k => ".cut " ++ toString k
def lst (ms : List Step) : String := "[" ++ ",".intercalate (ms.map stepStr) ++ "]"
def leastF (p : ℕ → Bool) (lo hi : ℕ) : Option ℕ := ((List.range hi).drop lo).find? p
def wstr : SegE (Option Src) → String
  | .atom none => "s"
  | .atom (some x) => "x" ++ toString x.code
  | .cat a b => "(" ++ wstr a ++ wstr b ++ ")"
  | .rep a m => wstr a ++ "^" ++ toString (m+1)
  | .cap a => "cap(" ++ wstr a ++ ")"
def s : SegE (Option Src) := .atom none
def x : SegE (Option Src) := .atom (some .seed)
def y : SegE (Option Src) := .atom (some (.mv .seed .seed))
def show7 (M : Mixed) (e : SegE (Option Src)) (lo hi : ℕ) : String :=
  let P := closeW M e
  let pe := parseE 4 (gStep .seed .seed) ((segOf P).length + 1) (slot (baseOf P)) (segOf P) []
  let same := (pe.map fun e' => decide (e'.den (advAtoms (gStep .seed .seed) LX) (slot (baseOf P)) = segOf P)).getD false
  let hd := wstr e ++ ": rows " ++ toString P.length ++ " code " ++ toString (Nat.pair 0 (Nat.pair 0 (wCode e)))
    ++ " parsed " ++ (pe.map wstr).getD "NONE" ++ " same rows " ++ toString same
  match leastF (fun f => (allWP 4 P f).isSome) lo hi with
  | none => hd ++ ": no result for fuel in [" ++ toString lo ++ "," ++ toString hi ++ ")"
  | some f =>
    let k := (allWP 4 P f).getD (9,[])
    hd ++ " least fuel " ++ toString f ++ " root " ++ toString k.1 ++ " steps " ++ toString k.2.length ++ "\n  " ++ lst k.2
#eval IO.println (show7 first s 25 45)
#eval IO.println (show7 first (.cap (.cap s)) 25 45)
#eval IO.println (show7 first (.cat s x) 25 45)
#eval IO.println (show7 first (.cat (.cat (.cat s x) (.cap (.cat s s))) x) 25 50)
#eval IO.println (show7 first (.cap (.cat (.cat s y) (.cap (.cat x (.rep s 2))))) 25 60)
#eval IO.println (show7 first (.cat s (.cat s s)) 25 45)
#eval IO.println (show7 first (.cat (.cap x) (.cap (.cap y))) 25 60)
#eval IO.println (show7 letterSrc (.cat (.cat y s) (.cap x)) 25 70)
#eval IO.println (show7 tRaise (.cat (.cap (.cat s x)) s) 25 80)
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
