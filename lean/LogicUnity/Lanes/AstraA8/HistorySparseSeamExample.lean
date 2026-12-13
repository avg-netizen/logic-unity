import LogicUnity.Lanes.AstraA8.HistorySparseDebt

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.SeamExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide

def left : Pat := base++[nodeRow 0 3,nodeRow 3 4]
def right : Pat := base++[nodeRow 0 3,nodeRow 0 4]
def badRow : R := ([0,1,5,6,7],2)
def crossing : Pat := [nodeRow 4 5,badRow]
def localRow : R := ([0,4,6,7,8],2)
def inside : Pat := [nodeRow 4 5,nodeRow 5 6,localRow]

theorem same_internal : predecessor (left++crossing) 5=4 ∧
    predecessor (right++crossing) 5=4 := by decide

theorem old_route_changes : Valid (left++crossing) ∧ Valid (right++crossing) ∧
    names (left++crossing) badRow=[2,3,4] ∧ names (right++crossing) badRow=[2,4] ∧
    (finish (left++crossing)).length=9 ∧ (finish (right++crossing)).length=8 := by
  exact ⟨valid_iff_syntax.mpr (by decide),valid_iff_syntax.mpr (by decide),
    by decide,by decide,by decide,by decide⟩

theorem inside_route_invariant : Valid (left++inside) ∧ Valid (right++inside) ∧
    names (left++inside) localRow=[5] ∧ names (right++inside) localRow=[5] ∧
    (finish (left++inside)).drop 4=(finish (right++inside)).drop 4 := by
  exact ⟨valid_iff_syntax.mpr (by decide),valid_iff_syntax.mpr (by decide),
    by decide,by decide,by decide⟩

/-- This is a literal M read of a stable donor. Only changing the
predecessor of an older row increases the number of completion faces. -/
def literalPrefix (long : Bool) : Pat :=
  base++[nodeRow 0 3,(if long then nodeRow 3 4 else nodeRow 0 4),
    ([0,2,3,5,6],2),nodeRow 0 6,nodeRow 4 7,nodeRow 0 8]

def literalTag : R := ([3,5,6,7,9,10],3)
def literalCopy : R := ([0,2,7,9,10],2)

theorem valid_literal (long : Bool) : Valid (literalPrefix long++[literalTag]) := by
  cases long <;> exact valid_iff_syntax.mpr (by decide)

theorem stable_literal (long : Bool) : Stable (literalPrefix long) := by
  have v := (valid_literal long).prefix (List.prefix_append .. : base<+:literalPrefix long)
    (List.prefix_append ..)
  apply RawStableSweep.to_stable v
  intro j _ hj
  unfold RawCompletionNormal.ReadyAt
  rw [List.getD_eq_getElem _ _ hj]
  change suitable (literalPrefix long)[j].1=true → Triv (literalPrefix long) (literalPrefix long)[j]
  intro suit
  have b := gap_bounds (v.rows j hj) suit
  apply (RawStableCopy.triv_iff_predecessor v b.1 (by omega)).mpr
  have fv : ∀ r∈literalPrefix long, suitable r.1=true →
      predecessor (literalPrefix long) (gapHi r)≤gapLo r := by
    cases long <;> unfold literalPrefix <;> decide
  exact fv _ (List.getElem_mem _) suit

theorem literal_completion_changes :
    (∀ long, Raw.case (literalPrefix long++[literalTag])=.M ∧
      copied (literalPrefix long++[literalTag])=some (literalPrefix long++[literalCopy])) ∧
    names (literalPrefix false++[literalCopy]) literalCopy=[4] ∧
    names (literalPrefix true++[literalCopy]) literalCopy=[3,4] ∧
    (M (literalPrefix false++[literalTag])).map List.length=some 10 ∧
    (M (literalPrefix true++[literalTag])).map List.length=some 11 := by
  refine ⟨?_,by decide,by decide,by decide,by decide⟩
  intro long
  cases long <;> decide

#print axioms same_internal
#print axioms old_route_changes
#print axioms inside_route_invariant
#print axioms stable_literal
#print axioms literal_completion_changes
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.SeamExample
