import LogicUnity.CrossRepo.RoadRankCSix
/-! Literal check, independent of the proof: on the tapes of two forests at the epsilon base
the raw case is `limit` and Qi's own `E m` is the tape of `cut (2^m)`.  One run, m = 1, 2. -/
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open BOPath BOPath.Above.Product PointerCover.Stack RoadRankA RoadRankC

/-- The rows of the forest tape at the epsilon base, written without `forest`. -/
def tape (x : F) : Pat :=
  stem ++ (factorRows ++ (epsStep (slot factorRows) ++
    (RoadRankA.tail (slot factorRows) (slot factorRows+2) ++
      enc x (slot factorRows+2) (slot factorRows+2+6))))

example (x : F) : tape x = stem ++ (factorRows ++ (forest x).op epsStep (slot factorRows)) := rfl

/-- `1 + ω^(1+ω)`: not in normal form, last leaf two levels down. -/
def y : F := .snoc (.snoc .nil .nil) (.snoc (.snoc .nil .nil) (.snoc .nil .nil))

#eval Raw.case (tape (path 3))
#eval [1,2].map fun m => decide (Raw.E (tape (path 3)) m = some (tape (cut (2^m) (path 3))))
#eval Raw.case (tape y)
#eval [1,2].map fun m => decide (Raw.E (tape y) m = some (tape (cut (2^m) y)))

/-- Candidate for the next step (not part of the law): the rows of `p_ep` moved under the
first tail row, root `17`, child `18`, unit row `(17,18,19,20)/1`. -/
def cand : Pat := tape (path 2) ++ [([17,18,19,20],1)]
#eval cand.drop 16
#eval Raw.case cand
#eval (Raw.M cand).map fun q => (q.length, q.drop 16)
