import LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks
import LogicUnity.CrossRepo.RoadCrossRootLeafRest
open Ordinal LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.PointerCover.Stack
open Alexander313.Carlson (coreBound)
open scoped Ordinal
-- 1. literally our statement, no hypothesis
theorem same : RoadCrossRoot.Open.BlocksAbove := GeminiCrossRootEpsBlocks.blocksAbove
-- 2. the same, written out
theorem plain : ∀ a : Ordinal.{0}, coreBound ≤ ε_ a → ε_ a < height (fun a => ε_ a) → ∃ U, Block U (ε_ a) := fun a l h => GeminiCrossRootEpsBlocks.blocksAbove a ⟨l,h⟩
#print RoadCrossRoot.Open.BlocksAbove
#print RoadCrossRoot.Open.EpsBlocks
#print axioms same
#print axioms plain
#check @GeminiCrossRootEpsBlocks.eps_advance_in_cone_eps
