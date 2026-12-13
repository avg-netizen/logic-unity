import LogicUnity.Lanes.AstraA8.HistoryPaidPredecessorRoutes
import LogicUnity.Lanes.AstraA8.HistoryInternalClearExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds.PaidRouteExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
open InternalClearExample (H₅ V caller complete ordinary)
open Unbounded.Example (P₄ P₅)

private theorem base_paid : Real Unbounded.Tape [4,3] P₄ := by
  have old := Unbounded.PaymentExample.dense_middle.tail
  have v : Unbounded.Tape P₅ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  refine old.restrictRight v.1 (clean_stable v.1 v.2) (by decide) (by decide) ?_
  intro i m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl<;>decide

theorem first_unpaid_control :
    Real Unbounded.Tape [4,3] H₅ ∧
    ∃ r∈ordinary, 5∈names (H₅++ordinary) r ∧
      FirstUnpaid [4,3] H₅ (H₅++ordinary) (gapHi r) (names (H₅++ordinary) r).reverse := by
  have c : Block Unbounded.Tape [4,3] 5 [nodeRow 0 5] :=
    Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)
  have h : H₅=P₄++[nodeRow 0 5] := rfl
  have s : Unbounded.Tape H₅ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have world : Real Unbounded.Tape [4,3] H₅ := by
    rw [h]
    exact base_paid.extend Unbounded.policy c (h ▸ s)
  have ⟨v,stable,lo,clear,_,_⟩ := InternalClearExample.literal_internal_packet_promotes_source
  have got := world.internal_promotion_first_unpaid v stable lo
    (fits_of_copy v (by decide) (by decide)) clear (Z:=complete) (x:=5)
    (by decide) (by decide) (by decide) (by decide) ⟨([3,4,5,8,9,10,11],3),by decide,by decide⟩
  exact ⟨world,by
    obtain ⟨r,m,_,_,e,c⟩ := got
    exact ⟨r,m,e,c⟩⟩

/-- Paying 5 in the old world removes the same actual promotion
from the list of missing saves. The result is about Clear, not
about the rank of every rebound completion. -/
theorem paid_route_control :
    Real Unbounded.Tape [5,4,3] H₅ ∧ Clear [5,4,3] 6 complete := by
  have c : Block Unbounded.Tape [4,3] 5 [nodeRow 0 5] :=
    Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)
  have h : H₅=P₄++[nodeRow 0 5] := rfl
  have s : Unbounded.Tape H₅ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have old : Real Unbounded.Tape [5,4,3] H₅ := by
    rw [h]
    exact Worlds.Real.cons Unbounded.policy base_paid (by decide) c (by decide) (h ▸ s)
  refine ⟨old,?_⟩
  have ov : Valid (H₅++ordinary) := valid_iff_syntax.mpr (by decide)
  have sh : Stable H₅ :=
    RawStableFrontier.stable_prefix InternalClearExample.literal_internal_packet_promotes_source.1
      InternalClearExample.literal_internal_packet_promotes_source.2.1
      ((List.prefix_append ..).trans (List.prefix_append ..))
  have guard (r : R) (mr : r∈ordinary) (fit : suitable r.1=true) :
      Covered [5,4,3] H₅ (gapHi r) ∧
        PaidRoute [5,4,3] H₅ (H₅++ordinary) (gapHi r) (names (H₅++ordinary) r).reverse := by
    have m : r∈[InternalClearExample.donor,nodeRow 0 7,InternalClearExample.rootWithFreePredecessor,
      ([3,4,8,9,10],2)] := mr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact ⟨.inr (.inl (by decide)),trivial⟩
    · exact ⟨.inl (by decide),trivial⟩
    · exact ⟨.inr (.inl (by decide)),trivial⟩
    exact ⟨.inr (.inr (by decide)),⟨.inl (.inr (.inl (by decide))),trivial⟩⟩
  have stays := old.finish_clear_under_source_routes ov sh (by unfold Clear;decide) guard
  exact stays

#print axioms first_unpaid_control
#print axioms paid_route_control
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds.PaidRouteExample
