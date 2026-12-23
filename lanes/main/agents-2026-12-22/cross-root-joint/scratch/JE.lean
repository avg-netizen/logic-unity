import JB
import LogicUnity.CrossRepo.RoadCrossRootWalkInverse
import LogicUnity.CrossRepo.RoadCrossRootLimitMissed
namespace LogicUnity.CrossRepo.RoadCrossRoot.Joint
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Trial Compose Compose.Tm OmegaLinedSeeds
def cl : Clause := fun f P => (allWS P f).map toE
def tapes : List (String × Pat) :=
  [("M0",M0),("M0*omega",omegaPointer (M0.drop 2)),("M0+1",inflate M0 (stem.drop 2)),
   ("M0+C",inflate M0 ((stem++factorRows).drop 2)),("C+M0",inflate (stem++factorRows) (M0.drop 2)),
   ("M0+M0",inflate M0 (M0.drop 2)),
   ("C*omega",omegaPointer ((stem++factorRows).drop 2))]
def show' (r : Option CutAddr) : String :=
  match r with | some i => s!"root {i.1}, {i.2.length} steps" | none => "none"
def probe (k n : ℕ) (p : String × Pat) : IO Unit := do
  let a ← IO.monoMsNow
  let r := compJ cl n k p.2
  IO.print s!"{p.1} [{p.2.length} rows], depth {k}, budget {n}: {show' r}"
  let b ← IO.monoMsNow
  let q := comp n k p.2
  IO.print s!" ({b-a} ms); without the clause: {show' q}"
  let c ← IO.monoMsNow
  IO.println s!" ({c-b} ms)"
#eval (tapes.drop 6).forM (probe 1 40)
#eval (tapes.drop 6).forM (probe 2 40)
end LogicUnity.CrossRepo.RoadCrossRoot.Joint
