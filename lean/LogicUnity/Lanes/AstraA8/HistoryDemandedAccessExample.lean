import LogicUnity.Lanes.AstraA8.HistoryDemandedAccess
import LogicUnity.Lanes.AstraA8.HistorySparseSeamExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.DemandedExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide SeamExample

def t : R := ([0,3,4,5,6],2)
def q : R := ([5,6,7],1)
def U : Pat := [t,([0,3,4,6,7],2)]

private theorem id_row : mapRow id=id := by funext x;simp [mapRow]

private theorem stable_context (W : Pat) (e : W=left ∨ W=right) : Stable W := by
  have v : Valid W := by rcases e with rfl|rfl <;> exact valid_iff_syntax.mpr (by decide)
  apply RawStableSweep.to_stable v
  intro j _ h
  unfold RawCompletionNormal.ReadyAt
  rw [List.getD_eq_getElem _ _ h]
  change suitable W[j].1=true → Triv W W[j]
  intro awake
  have bounds := gap_bounds (v.rows j h) awake
  apply (RawStableCopy.triv_iff_predecessor v bounds.1 (by omega)).mpr
  have quiet : ∀ u∈W,suitable u.1=true → predecessor W (gapHi u)≤gapLo u := by
    rcases e with rfl|rfl <;> decide
  exact quiet _ (List.getElem_mem h) awake

private theorem matching_demands : DemandedRoutes left right (fun _=>True) id U := by
  intro u m awake
  refine ⟨fun _ _=>True.intro,?_⟩
  simp only [U,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> decide

/-- A literal internal M succeeds under demanded-route transport
even though the marked old predecessor archive is false. -/
theorem mirror_with_wrong_archive :
    ¬ArchiveMap left right id (fun _=>True) ∧
    Raw.case (left++[t,q])=.M ∧ Raw.case (right++[t,q])=.M ∧
    M (left++[t,q])=some (left++U) ∧ M (right++[t,q])=some (right++U) := by
  constructor
  · intro wrong
    have bad := wrong.edge 4 trivial (by decide) (by decide)
    exact (by decide : ¬ predecessor right (id 4)=id (predecessor left 4)) bad
  have sameLen : left.length=right.length := by decide
  have shift : ∀ x,left.length<x → id x=x+(right.length-left.length) := by
    intro x _
    change x=x+(right.length-left.length)
    omega
  have F : Ren left.length right.length (fun _=>True) id :=
    ⟨by decide,by decide,fun _ _=>trivial,fun _ _=>rfl,fun _ _=>trivial,shift,fun _ _ h=>h⟩
  have v : Valid (left++[t]++[q]) := valid_iff_syntax.mpr (by decide)
  have w : Valid (right++([t]:Pat).map (mapRow id)++[mapRow id q]) := valid_iff_syntax.mpr (by decide)
  have cp : copied (left++[t]++[q])=some (left++U) := by decide
  have check (D : Pat) (r : copied (left++[t]++[q])=some (left++D)) :
      Valid (left++D) → Valid (right++D.map (mapRow id)) → OnRows (fun _=>True) D →
        DemandedRoutes left right (fun _=>True) id D := by
    have e := List.append_cancel_left (Option.some.inj (r.symm.trans cp))
    subst D
    exact fun _ _ _=>matching_demands
  have fits := fits_of_copy_pos w (by decide) (by decide) (by decide)
  obtain ⟨D,e,g,_⟩ := internal_M_by_routes F v w (stable_context left (.inl rfl))
    (stable_context right (.inr rfl)) (fun _ _ _ _=>trivial) (by decide) fits check
  have dn : left++D=left++U := Option.some.inj (e.symm.trans (by decide))
  have eq := List.append_cancel_left dn
  subst D
  exact ⟨by decide,by decide,e,by simpa only [id_row,List.map_id,id_eq,List.append_assoc,List.singleton_append] using g⟩

def liveRow : R := ([0,3,5,6,7],2)
def liveBody : Pat := [nodeRow 4 5, liveRow]

/-- The mismatch can also be ignored when the two sweeps really
insert a new face: the queried chain stops at the old cutoff. -/
theorem live_route_with_wrong_archive :
    names (left++liveBody) liveRow=[4] ∧ names (right++liveBody) liveRow=[4] ∧
    (finish (left++liveBody)).length=(left++liveBody).length+1 ∧
    finish (right++liveBody)=right++(finish (left++liveBody)).drop left.length := by
  have sameLen : left.length=right.length := by decide
  have shift : ∀ x,left.length<x → id x=x+(right.length-left.length) := by
    intro x _
    change x=x+(right.length-left.length)
    omega
  have F : Ren left.length right.length (fun _=>True) id :=
    ⟨by decide,by decide,fun _ _=>trivial,fun _ _=>rfl,fun _ _=>trivial,shift,fun _ _ h=>h⟩
  have v : Valid (left++liveBody) := valid_iff_syntax.mpr (by decide)
  have w : Valid (right++liveBody.map (mapRow id)) := valid_iff_syntax.mpr (by decide)
  have routes : DemandedRoutes left right (fun _=>True) id liveBody := by
    intro u m awake
    refine ⟨fun _ _=>True.intro,?_⟩
    simp only [liveBody,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact (Bool.false_ne_true ((show suitable (nodeRow 4 5).1=false by decide).symm.trans awake)).elim
    · decide
  have e := (finish_of_demanded_routes F v w (stable_context left (.inl rfl))
    (stable_context right (.inr rfl)) (fun _ _ _ _=>trivial) routes).1
  exact ⟨by decide,by decide,by decide,by simpa only [id_row,List.map_id] using e⟩

#print axioms live_route_with_wrong_archive
#print axioms mirror_with_wrong_archive
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.DemandedExample
