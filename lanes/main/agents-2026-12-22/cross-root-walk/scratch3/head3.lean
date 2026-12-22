import LogicUnity.CrossRepo.RoadCrossRootWalkCompile
import LogicUnity.CrossRepo.RoadCrossRootIncSame

/-!
# CROSS-ROOT: a limit clause that runs

`sameG` (the clause for closing rows over a Mixed base with the same head, sibling lane) as
a runnable copy with a name with cuts as output.

* `writeSmallR`, `writeSmall_specR`: the sum writer with digits below the seed, on the copies
  of round 2. `atRootR`: the navigator as a trial. `nameHeadR`, `nameHead_hitsR`: the
  compiler on heads with such sums, ending in the navigator in place of the scan `atRoot`.
* `sameGR`: the clause. `LimitLawOnC`: soundness on every target and halting on a class, for
  programs with names with cuts as output. **`sameGR_law : LimitLawOnC SameG sameGR`**,
  `sameGR_names`. The class `SameG` is the sibling lane's, unchanged.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

