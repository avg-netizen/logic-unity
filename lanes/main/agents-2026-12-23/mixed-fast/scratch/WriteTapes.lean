import LogicUnity.CrossRepo.RoadMixedFastTape
import LogicUnity.CrossRepo.RoadCrossRootToolMain
/-! Writes some Mixed tapes as text, for the trials with `MixedTape.lean` and `tape.sh`. -/
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.RoadMixedFast LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli
def tp (e : Expr) : LogicUnity.TrackA.Raw.Pat := stem ++ (printF 0 (epsStep 5) e).1
def rgt : ℕ → Expr | 0 => .seed | n+1 => .move 0 .seed (rgt n) []
def kid : ℕ → Expr | 0 => .seed | n+1 => .move 0 .seed .seed [(some (kid n), 0)]
def rai (n : ℕ) : Expr := .move n .seed .seed []
def mixd : ℕ → Expr | 0 => .seed | n+1 => .move n (rai n) (mixd n) [(some (mixd n), 0)]
def expo (m : ℕ) : Mixed := .move .seed .seed 1 (fun _ => .seed) (List.range (m+2) ++ (List.range m).reverse.map (· + 2))
#eval show IO Unit from do
  for (s, e) in [("right1", rgt 1), ("right3", rgt 3), ("right6", rgt 6), ("kid1", kid 1), ("kid2", kid 2), ("kid5", kid 5), ("kid12", kid 12), ("right32", rgt 32), ("mix2", mixd 2), ("mix3", mixd 3)] do
    IO.FS.writeFile s!"tapes/{s}.txt" (showTape (tp e) ++ "\n")
  IO.FS.writeFile "tapes/long72.txt" (showTape (Mixed.tape epsStep (.move .seed (.move (.move .seed .seed 0 Fin.elim0 []) .seed 0 Fin.elim0 []) 0 Fin.elim0 [])) ++ "\n")
  IO.FS.writeFile "tapes/word20.txt" (showTape ((expo 20).tape epsStep) ++ "\n")
  IO.FS.writeFile "tapes/word48.txt" (showTape ((expo 48).tape epsStep) ++ "\n")
