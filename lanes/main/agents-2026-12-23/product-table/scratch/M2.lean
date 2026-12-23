import LogicUnity.CrossRepo.RoadCrossRootOpsPlace
import LogicUnity.CrossRepo.RoadCrossRootWqoTrb
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te childOf unLift)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
def tm (s : String) (f : Unit → String) : IO Unit := do
  let a ← IO.monoMsNow
  let q ← IO.lazyPure f
  let b ← IO.monoMsNow
  IO.println s!"  {s}: {q}, {b-a} ms"
def tS : Te Ix := (descI factorRows).getD .z
def tW : Te Ix := Te.pow Te.one
def tQ := Te.mulT tS tS
def go (n : String) (t : Te Ix) : IO Unit := do
  tm "write" fun _ => toString (tapeZ t).length
  let P := tapeZ t
  IO.println s!"{n}, {P.length} rows"
  tm "syntax" fun _ => toString (OmegaLinedSeeds.patternSyntax P)
  tm "noteFor" fun _ => toString (noteFor P).isSome
  tm "stable" fun _ => toString (stableOK P)
  tm "splits" fun _ => toString ((List.range P.length).filter fun c => decide ((2 < c ∧ c < P.length) ∧ P = inflate (P.take c) (unLift (c-2) (P.drop c)) ∧ stableOK (P.take c) = true ∧ isolatedOK (unLift (c-2) (P.drop c)) = true))
  tm "childOf" fun _ => toString ((childOf P).map List.length)
  tm "rdB" fun _ => toString (rdB (P.drop 3)).isSome
  tm "expoP" fun _ => toString (expoP (rowsFuel (P.length-3)) (P.drop 3)).1.isSome
#eval go "seed^2+seed" (Te.add tQ tS)
#eval go "seed^seed" (Te.opowT tS tS)
#eval go "sums" (Te.add (Te.opowT tS tS) (Te.add tQ (Te.add tS Te.one)))
#eval go "tower" (Te.opowT tS (Te.opowT tS tS))
