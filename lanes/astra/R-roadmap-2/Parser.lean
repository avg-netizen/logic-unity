import LogicUnity.CrossRepo.RealizeQiTrace
import LogicUnity.CrossRepo.PointerCoverParseWqo
import LogicUnity.CrossRepo.RealizeTapePointwiseCounter
import LogicUnity.CrossRepo.RealizeQiCompletion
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
theorem no_counter (T : ℕ → Pat) : ¬InLanguage T Counter.tape := by
  rintro ⟨p, _, h⟩
  have l := congrArg List.length h
  rw [Mixed.tape, List.length_append, show stem.length = 3 by decide,
    show Counter.tape.length = 4 by decide] at l
  have := rows_bound T p
  omega

#eval RealizeQiTrace.requests RealizeQiCompletion.middle 3
#print axioms no_counter
end LogicUnity.CrossRepo.RoadmapExchange
