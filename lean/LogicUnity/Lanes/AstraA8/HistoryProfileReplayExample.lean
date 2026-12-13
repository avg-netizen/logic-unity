import LogicUnity.Lanes.AstraA8.HistoryProfileReplay
import LogicUnity.Lanes.AstraA8.HistorySparseSeamExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open SeamExample

theorem literal_fits (b : Bool) : Fits literalTag (spanRows (literalPrefix b) literalTag) := by
  apply fits_of_copy (valid_literal b) (by decide)
  rw [(literal_completion_changes.1 b).2]
  exact Option.some_ne_none _

theorem profile_fixture :
    profileTable (literalPrefix false) literalTag=[(3,[4,2,1,0])] ∧
    profileTable (literalPrefix true) literalTag=[(3,[4,3,2,1,0])] ∧
    (∀ b, M (literalPrefix b++[literalTag]) =
      some (literalPrefix b++profileSweep (profileTable (literalPrefix b) literalTag)
        (act literalTag) ((literalPrefix b).length+1) (spanRows (literalPrefix b) literalTag) [])) := by
  refine ⟨by decide,by decide,?_⟩
  intro b
  exact literal_M_replay (valid_literal b) (stable_literal b) (by decide) (literal_fits b)

#print axioms profile_fixture
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
