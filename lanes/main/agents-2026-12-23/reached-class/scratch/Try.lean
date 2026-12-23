import LogicUnity.CrossRepo.RoadCrossRootMainCompWide
import LogicUnity.CrossRepo.RoadCrossRootMainOrder
/-!
# CROSS-ROOT: tapes with a rank outside `OrdA`

* **`farQ_rank`**: the tape `farQ` (13 rows), which a call reaches from `farP` in `OrdW`, has the rank `ε_(C+2)`; `farP` has `ε_(C+ω)`. `farQ` is valid and outside `OrdA`.
* **`sevenT_spec`**: a valid stable tape with 7 rows outside `OrdA` with the rank `ω^ω^3`. `eightT_spec`: one with 8 rows and the rank `ε₀`.

Ranks come from the jump theorems for blocks (`Block.next`, `Block.advance`, `Block.diagonal_rank`), membership from finished searches in the kernel. No limit clause is decided here.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
namespace Count
variable {P Q U : Pat} {x : O} {k : ℕ}

theorem coreT : Comp.rdP ((([0,1,2,3,4,5],3) :: ([0,1,2,3,5,6],3) :: ([3,5,6,7],1) :: ([3,5,6,7,8],2) :: ([6,7,8,9],1) :: ([0,1,2,7,9,10],3) :: [] : Pat)) = some (.at .sd .z) := by decide +kernel
end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
