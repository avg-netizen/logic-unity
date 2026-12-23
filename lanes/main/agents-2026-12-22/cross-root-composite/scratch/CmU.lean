import CmG
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Trial
open scoped Ordinal
open Tm
deriving instance Repr for Tm
def seedT : Pat := stem++factorRows
def tapes : List (String × Pat) :=
  [("1",stem),
   ("omega^2",stem++product atomRows atomRows),
   ("eps0",stem++rootZero),
   ("eps0^2 literal",stem++product rootZero rootZero),
   ("eps0^omega literal",stem++layer 1 rootZero atomRows),
   ("eps0^eps0",stem++Calc.ready rootZero),
   ("eps1",stem++Product.advance rootZero),
   ("eps_omega",stem++(rootZero++Product.placed epsStep atomRows (slot rootZero))),
   ("omega*eps0 literal",stem++product atomRows rootZero),
   ("C",seedT),
   ("C*omega",omegaPointer (seedT.drop 2)),
   ("C+1",inflate seedT (stem.drop 2)),
   ("C+eps0^2",inflate seedT ((stem++product rootZero rootZero).drop 2)),
   ("eps0^2+C",inflate (stem++product rootZero rootZero) (seedT.drop 2)),
   ("(C+eps0)*omega",omegaPointer ((inflate seedT ((stem++rootZero).drop 2)).drop 2))]
def big := tapes.drop 12
def show' (r : Option CutAddr) : String := match r with | some i => s!"root {i.1}, {i.2.length} steps" | none => "none"
def probe (k n : ℕ) (p : String × Pat) : IO Unit := do
  let a ← IO.monoMsNow
  let r := comp n k p.2
  IO.print s!"{p.1}: depth {k}, budget {n}: {show' r}"
  let b ← IO.monoMsNow
  IO.println s!"  ({b-a} ms)"
#eval do
  for p in big do
    for n in [16,24,40] do
      for k in [2,3] do probe k n p
#eval do
  for p in big do
    let a ← IO.monoMsNow
    let q := (nameQ 0 60 p.2).isSome
    IO.print s!"nameQ 0 60 on {p.1}: {q}"
    let b ← IO.monoMsNow
    IO.println s!" ({b-a} ms)"
end LogicUnity.CrossRepo.RoadCrossRoot.Compose
