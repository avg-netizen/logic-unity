import LogicUnity.Lanes.AstraA8.HistoryProfileFullInternal

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.InternalClearExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide

def H₅ : Pat := base++[nodeRow 0 3,nodeRow 0 4,nodeRow 0 5]
def donor : R := ([3,4,5,6,7],2)
def rootWithFreePredecessor : R := ([3,4,5,8,9],2)
def V : Pat := [donor,nodeRow 0 7,rootWithFreePredecessor]
def caller : R := ([5,6,7,8,9,10],3)
def ordinary : Pat := V++[([3,4,8,9,10],2)]
def complete : Pat := V++[([3,4,5,8,9,10],3),([3,4,5,8,9,10,11],3)]

/-- The internal ordinary copy leaves 5 free (not a source).
The actual completion follows 8 → 5 and manufactures a new
external source 5. The tape is valid and complete before the call;
this is a syntactic promotion, not an unrankedness assertion. -/
theorem literal_internal_packet_promotes_source :
    Valid (H₅++V++[caller]) ∧ Stable (H₅++V++[caller]) ∧
    H₅.length<cutLo caller ∧ Clear [4,3] 6 (V++[caller]) ∧
    InternalPacketLoss H₅ (V++[caller]) complete [4,3] 6 ∧
    ¬Clear [4,3] 6 complete := by
  have v : Valid (H₅++V++[caller]) := valid_iff_syntax.mpr (by decide)
  have s : Stable (H₅++V++[caller]) := by
    apply RawStableSweep.to_stable v
    intro j _ h
    change j<9 at h
    unfold RawCompletionNormal.ReadyAt Triv
    interval_cases j <;> decide
  refine ⟨v,s,by decide,by unfold Clear;decide,?_,?_⟩
  · exact ⟨ordinary,by decide,by decide,by unfold Clear;decide,by decide,
      ([3,4,8,9,10],2),by decide,by decide,by decide⟩
  intro h
  have atFive := h ([3,4,5,8,9,10,11],3) (by decide) 5 (by decide)
  rcases atFive with a|b|c|d
  · exact (by decide : ¬(5:ℕ)≤2) a
  · exact (by decide : 5∉([4,3]:List ℕ)) b
  · exact (by decide : ¬(6:ℕ)≤5) c
  exact d.2 (by decide)

#print axioms literal_internal_packet_promotes_source
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.InternalClearExample
