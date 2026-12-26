-- Origin: logic-unity, module LogicUnity.CrossRepo.RelativeWallWitnessWindow; 5 of 71 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.DotRelativeLocalCompletion
import LogicUnity.CrossRepo.RelativeWallWitness

/-! # RelativeWallWitnessWindow

1 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RelativeWallWitness:
`wallSupply_of_bounded`.
-/

namespace LogicUnity.CrossRepo.RelativeWallWitness

open Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel1_le)

open RnKappaIndex (BoundedReach)

open RnCarlson2016Part1Sec2 (AddIndec)

open RelativeKappaWallRecurrence

open DotRelativeWitnessedRecurrence (RecData)

/-- **The witnessed earlier-wall supply of the relative order reduction**, wherever the
exceptional reaches below the chart index are bounded. -/
theorem wallSupply_of_bounded {ρ α : O} (hρ : AddIndec ρ)
    (hb : ∀ i < α, BoundedExceptions ρ i) : DotRelativeLocalCompletion.WallSupply ρ α :=
  fun i hi => relWitnessed_of_bounded hρ (hb i hi)

end LogicUnity.CrossRepo.RelativeWallWitness
