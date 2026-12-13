import LogicUnity.Lanes.AstraA8.HistoryExternalSourceGuard

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds.ExternalSourceGuardExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₉ tag)
set_option maxHeartbeats 1000000

def readSlice : Pat := [nodeRow 3 5,nodeRow 4 6]
def completedSuffix : Pat := [nodeRow 8 10,nodeRow 9 11]

/-- The same actual read is Clear exactly after its moved old
sources have been covered. The original ranked call is not
claimed to be unranked merely because the smaller family fails. -/
theorem actual_old_source_test :
    Real Unbounded.Tape [5,4,3] P₉ ∧
    ¬MovedOldSourcesPaid [5,4,3] P₉ [] tag ∧ ¬Clear [5,4,3] 10 completedSuffix ∧
    Clear [9,8,7,6,5,4,3] 10 completedSuffix ∧ Ranked (P₉++[tag]) := by
  have tiny := Unbounded.Example.two_fresh.1
  have full := Unbounded.Example.paid
  have native : Valid (P₉++[]++[tag]) := valid_iff_syntax.mpr (by decide)
  have plain : Unbounded.Tape P₉ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have stable := clean_stable plain.1 plain.2
  have hFit := fits_of_copy native (by decide) (by decide)
  have cp := (finish_copy native (show copied (P₉++[]++[tag])=some (P₉++completedSuffix) by decide)).1
  rw [show M (P₉++[]++[tag])=some (P₉++completedSuffix) by decide,Option.some.injEq] at cp
  have out : (finish (P₉++([]++(spanRows (P₉++[]) tag).map (mapRow (act tag))))).drop P₉.length
      =completedSuffix := by
    rw [show P₉++([]++(spanRows (P₉++[]) tag).map (mapRow (act tag)))=P₉++completedSuffix by decide,
      ←cp,List.drop_left]
  have demand : ¬MovedOldSourcesPaid [5,4,3] P₉ [] tag := by
    intro g
    exact (by decide : 8∉([5,4,3]:List ℕ)) (g (nodeRow 3 5) (by decide) (by decide) (by decide) (by decide))
  have failed : ¬Clear [5,4,3] 10 completedSuffix := by
    intro c
    have p := tiny.external_completed_clear_iff native stable (by unfold Clear;decide)
      (by decide) (by decide) (by decide) (by decide) hFit
    change Clear [5,4,3] (P₉.length+1) completedSuffix at c
    exact demand (p.mp (out.symm ▸ c)).1
  have pass : Clear [9,8,7,6,5,4,3] 10 completedSuffix := by
    have checklist := full.external_completed_clear_iff native stable (by unfold Clear;decide)
      (by decide) (by decide) (by decide) (by decide) hFit
    apply out ▸ checklist.mpr ?_
    constructor
    · intro t m _ _ _
      rw [show spanRows (P₉++[]) tag=readSlice by decide] at m
      simp only [readSlice,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> decide
    intro t m live
    rw [show []++(spanRows (P₉++[]) tag).map (mapRow (act tag))=completedSuffix by decide] at m
    simp only [completedSuffix,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · have off : suitable (nodeRow 8 10).1=false := by decide
      rw [off] at live
      cases live
    have off : suitable (nodeRow 9 11).1=false := by decide
    rw [off] at live
    cases live
  exact ⟨tiny,demand,failed,pass,Unbounded.Example.two_fresh.2.2.2.2.2.2⟩

#print axioms actual_old_source_test
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds.ExternalSourceGuardExample
