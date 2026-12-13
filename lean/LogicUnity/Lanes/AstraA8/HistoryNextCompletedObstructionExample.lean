import LogicUnity.Lanes.AstraA8.HistoryNextCompletedObstruction
import LogicUnity.Lanes.AstraA8.HistoryCompletedReadPrefixExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide Worlds
set_option maxHeartbeats 1000000

def higher : Pat := (control false).take 6++[nodeRow 5 7]++(control false).drop 7
def fullSaves : List ℕ := [11,10,9,8,7,6,5,4,3]
def smallSaves : List ℕ := [7,6,5,4,3]

private theorem stableHigher : Stable higher := by
  have v : Valid higher := valid_iff_syntax.mpr (by decide)
  apply RawStableSweep.to_stable v
  intro j _ h
  unfold RawCompletionNormal.ReadyAt
  rw [List.getD_eq_getElem _ _ h]
  change suitable higher[j].1=true → Triv higher higher[j]
  intro yes
  have b := gap_bounds (v.rows j h) yes
  apply (RawStableCopy.triv_iff_predecessor v b.1 (by omega)).mpr
  have check : ∀ t∈higher,suitable t.1=true → predecessor higher (gapHi t)≤gapLo t := by decide
  exact check _ (List.getElem_mem _) yes

/-- The next donor row is literally identical, but its
receiving predecessor route has a new element. Both M calls
are genuine and the receiving write has one more face. -/
theorem actual_next_route_failure :
    CompletedPrefixTest fullSaves (control false) higher [] caller id 0 ∧
    RelativePrefixTest fullSaves (control false) higher [] caller id 1 ∧
    ¬CompletedPrefixTest fullSaves (control false) higher [] caller id 1 ∧
    names (control false++[firstOrdinary]) firstOrdinary=[7,8] ∧
    names (higher++[firstOrdinary]) firstOrdinary=[5,7,8] ∧
    ∃ A Z, M (control false++[caller])=some A ∧
      M (higher++[caller])=some Z ∧ Z.length=A.length+1 := by
  refine ⟨completedPrefixTest_zero (by simpa only [List.append_nil] using (actual_packet_seam false).2.1)
    (by simpa only [List.map_nil,List.append_nil] using stableHigher),
    by unfold RelativePrefixTest;decide,?_,by decide,by decide,?_⟩
  · intro fail
    have m : firstOrdinary∈OrdinaryReadPrefix (control false) [] caller 1 := by decide
    have e := (fail.2.1 firstOrdinary m (by decide)).2
    exact (by decide : names (higher++[firstOrdinary]) firstOrdinary≠
      (names (control false++[firstOrdinary]) firstOrdinary).map id) e
  exact ⟨control false++built,finish (higher++[firstOrdinary]),by decide,by decide,by decide⟩

/-- The two real read computations and the two route lists
agree. It is the newly inserted old address 8, not a donor
or archive disagreement, that fails the packet guard. -/
theorem actual_next_packet_payment_failure :
    RelativePrefixTest smallSaves (control false) (control false) [] longerRead id 1 ∧
    DemandedRoutes (control false) (control false)
      (Names smallSaves 12 [longerRead]) id (OrdinaryReadPrefix (control false) [] longerRead 1) ∧
    ¬PacketsOn smallSaves (control false) (OrdinaryReadPrefix (control false) [] longerRead 1) := by
  refine ⟨by unfold RelativePrefixTest;decide,?_,?_⟩
  · intro t m _
    have hit : t=firstOrdinary := by
      change t∈[firstOrdinary] at m
      exact List.mem_singleton.mp m
    subst t
    change (∀ x∈[7,8], Names smallSaves 12 [longerRead] x) ∧
      names (control false++[mapRow id firstOrdinary]) (mapRow id firstOrdinary)=
        (names (control false++[firstOrdinary]) firstOrdinary).map id
    refine ⟨?_,by decide⟩
    intro x m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact .inr (.inl (by decide))
    exact .inr (.inr (.inr ⟨longerRead,by simp,by decide⟩))
  intro g
  have m : firstOrdinary∈OrdinaryReadPrefix (control false) [] longerRead 1 := by decide
  have need := g firstOrdinary m (by decide)
  have e := need 8 (by decide) (by decide) (by decide)
  exact (by decide : ¬(8∈smallSaves ∨ hd firstOrdinary<3 ∧ ∀ x∈smallSaves,x<8)) e

#print axioms actual_next_route_failure
#print axioms actual_next_packet_payment_failure
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
