import LogicUnity.CrossRepo.RoadRankAChain
/-! Literal check of the raw calls of the 17-row tape, independent of the proof:
its case is `limit`, and its `m`-th expansion is the witness of `H_(2^m-1)`. -/
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open BOPath BOPath.Above.Product PointerCover.Stack RoadRankA
def family (T : ℕ → Pat) (n : ℕ) : Pat :=
  stem ++ (factorRows ++ largeRows (lifted T n) (slot factorRows))
#eval Raw.case (peak epsStep)
#eval (peak epsStep).length
#eval [1,2,3].map fun m => decide (Raw.E (peak epsStep) m = some (family epsStep (2^m-1)))
#check @RoadRankA.attained
#check @RoadRankA.all_room
#check @RoadRankA.TailOp.Sound.diag
#check @RoadRankA.height_eq
#check @RoadRankA.beyond
#check @RoadRankA.TailOp.Chain.limit_sound
#check @RoadRankA.second_block
