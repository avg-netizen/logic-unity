import LogicUnity.CrossRepo.PointerCoverParseWqo
import LogicUnity.CrossRepo.BOPathCalibrateLarge
import LogicUnity.CrossRepo.RealizeTapePointwiseCounter
import LogicUnity.CrossRepo.RealizeQiCompletion
import LogicUnity.CrossRepo.RoadmapOffset
import LogicUnity.CrossRepo.HeightWilkenTraceHeight
import LogicUnity.CrossRepo.JointPinsCardinalViewClosure
import LogicUnity.CrossRepo.BOPathProjectionDichotomy

namespace LogicUnity.CrossRepo.RoadmapExchange
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA RealizeTapePointwise
open BOPath.Above BOPath.Above.Product PointerCover.Stack Mixed.Parse
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
noncomputable def E : O → O := fun x => ε_ x

#eval (decode (epsStep 5) Counter.tape).isSome
#eval (Counter.tape.length, stem.length, factorRows.length, Named.bo.length, BOGainLimit.gainLimit.length)
#eval BOGainLimit.gainLimit
#eval (decode (epsStep 5) BOGainLimit.gainLimit).isSome
#eval (List.range BOGainLimit.gainLimit.length).map fun i =>
  (i, suitable (BOGainLimit.gainLimit.getD i ([],0)).1, RealizeQiTrace.requests BOGainLimit.gainLimit i)
#check RealizeQiUniversality.action
#check RealizeQiUniversality.equality
#check JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.onto
#check BOPath.Projection.stable_spectrum
#check BOPath.Projection.all_spectrum
#check BOPath.Projection.below_stable
#check Mixed.exact
#check core_power

theorem no_counter (T : ℕ → Pat) : ¬InLanguage T Counter.tape := by
  rintro ⟨p, _, h⟩
  have l := congrArg List.length h
  rw [Mixed.tape, List.length_append, show stem.length = 3 by decide,
    show Counter.tape.length = 4 by decide] at l
  have := rows_bound T p
  omega

theorem level_zero : ceilingAt (stage E 0) = largeVeblen (coreBound+1) :=
  BOPath.Calibration.large_value

theorem attained {T : ℕ → Pat} {F : O → O} (g : Jumps T F) (n : ℕ) :
    Block (factorRows ++ largeRows (lifted T n) (slot factorRows)) (ceilingAt (stage F n)) :=
  (support g n).large.step factor_block core_power (by decide)

theorem omitted {T : ℕ → Pat} {F : O → O} (g : Jumps T F) (n : ℕ) (p : Mixed) :
    p.rank F ≠ ceilingAt (stage F n) := by
  by_cases h : n+1 < p.grade
  · exact (Mixed.above g p h).ne'
  · exact (Four.upper g p.shape (le_of_not_gt h)).ne

#print axioms no_counter
#print axioms level_zero
#print axioms attained
#print axioms omitted
end LogicUnity.CrossRepo.RoadmapExchange
