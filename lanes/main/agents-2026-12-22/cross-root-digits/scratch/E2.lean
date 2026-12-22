import DigD
import LogicUnity.CrossRepo.RoadCrossRootWalkRun

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open RawFrozenSuffixCopy RawTransientClosure RawReplicaSweep
open LogicUnity.Lanes.AstraA6.BlockAmplification RawIsolatedProduct
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q U V W X D B : Pat} {a b c v x y : O}
variable {n : ℕ} {ss : List Step} {pre ds : Digits} {lt : List Step → Bool} {s t : DState}



def oneN : CutAddr := (0,[.cut 3])
def vN : CutAddr := (0,moveWalk ++ [.call 0])
def cN : CutAddr := (0,seedWalk ++ [.call 0])
def shape (r : Option (Digits × List Step)) := r.map fun r => (r.1.map fun p => (p.1.length,p.2),r.2.length,r.2)
def timed {α : Type} [Repr α] (s : String) (x : Unit → α) : IO Unit := do
  let a ← IO.monoMsNow; let y := repr (x ()); IO.println s!"{s}: {y}"; let b ← IO.monoMsNow; IO.println s!"  {b-a} ms"



def brief (r : Option CutAddr) : String := match r with
  | none => "none"
  | some i => s!"root {i.1} steps {i.2.length} : " ++ String.intercalate " " (i.2.map fun | .call i => s!"c{i}" | .cut k => s!"k{k}")
def dg (n f : ℕ) (r : Option CutAddr) : String := match r with
  | none => "none"
  | some i => match digitsOf epsStep n f i with
    | none => "no digits"
    | some d => s!"{repr (d.1.map fun p => (p.1.length,p.2))}"

#eval timed "V*w" fun _ => brief (timesOmegaR epsStep 60 vN)
#eval timed "V+C" fun _ => brief (addR epsStep 60 vN cN)
#eval timed "C+V" fun _ => brief (addR epsStep 60 cN vN)
