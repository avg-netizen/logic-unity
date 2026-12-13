import LogicUnity.Lanes.AstraA8.HistoryParkAtEarlyFence
import LogicUnity.Lanes.AstraA8.HistoryParkInteriorAndTailExample
import LogicUnity.Lanes.AstraA8.HistoryEarlyInteriorFenceExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
set_option maxHeartbeats 2400000

def earlyFreshPrep : Pat := [nodeRow 8 11]
def earlyFreshSuffix : Pat := passiveTwoRows 12 11
def earlyFreshOld := both₁₀++earlyFreshPrep++earlyFreshSuffix
def earlyFreshCaller : R := ([5,8,10,12,14,15],2)

private theorem early_live : Worlds.InteriorLive [5,4,3] earlyFreshOld earlyFreshCaller bothLive := by
  refine ⟨both_live_placement.fixes,both_live_placement.left,?_,?_,?_⟩
  · intro x m low
    exact both_live_placement.below x m low
  · intro a b ma mb old ab
    exact both_live_placement.order ma mb old ab
  · intro t mt x mx old
    have m : Worlds.beforeSecondNames [5,4,3] bothOld bothCall x := .inr (.inr ⟨t,mt,mx⟩)
    have bound := both_old_live m old
    rcases show x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 by omega with rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · have e : spanRows earlyFreshOld earlyFreshCaller=[nodeRow 5 10,nodeRow 8 11] := by decide
      rw [e] at mt
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mt
      rcases mt with rfl|rfl <;> contradiction
    · have e : spanRows earlyFreshOld earlyFreshCaller=[nodeRow 5 10,nodeRow 8 11] := by decide
      rw [e] at mt
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mt
      rcases mt with rfl|rfl <;> contradiction
    · decide

/-- A genuinely passive old name 11 makes the target
suffix non-Tight, so a buffer immediately at target 12
would fail. The earlier paid cut moves old 11 above the
temporary root slots while certifying the real call. -/
theorem early_parking_pays_non_tight_fresh_target :
    History.needsTarget [10,9,8,7,6,5,4,3] earlyFreshOld earlyFreshCaller ∧
    ¬ Tight [10,8,5] 12 earlyFreshSuffix ∧
    Ranked (earlyFreshOld++[earlyFreshCaller]) ∧
    M (earlyFreshOld++[earlyFreshCaller])=some (earlyFreshOld++[nodeRow 10 14,nodeRow 12 15]) := by
  have old : Unbounded.Tape bothOld := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have h : Unbounded.Tape both₁₀ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have w : Unbounded.Tape earlyFreshOld := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have t : Unbounded.Tape (earlyFreshOld++[earlyFreshCaller]) := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have donorPre : Unbounded.Real [10,9,8,7,6,5,4,3] both₁₁ :=
    both_donor.restrictRight old.1 (clean_stable old.1 old.2) (by decide) (by decide) (by decide)
  have activePre : Unbounded.Real [10,8,5] both₁₀ :=
    both_active_context.tail.restrictRight old.1 (clean_stable old.1 old.2) (by decide) (by decide) (by decide)
  have donorEnd : Worlds.Block Unbounded.Tape [10,9,8,7,6,5,4,3] 12 earlyFreshSuffix :=
    passive_two_rows_block (by decide) (by decide) (by unfold Clear;decide)
  have donor : Unbounded.Real [10,9,8,7,6,5,4,3] earlyFreshOld := by
    change Unbounded.Real [10,9,8,7,6,5,4,3] (both₁₁++earlyFreshSuffix)
    exact Worlds.Real.extend Unbounded.policy donorPre donorEnd w
  have prep : Worlds.Block Unbounded.Tape [10,8,5] 11 earlyFreshPrep :=
    Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)
  have target : Worlds.Block Unbounded.Tape [10,8,5] 12 earlyFreshSuffix :=
    passive_two_rows_block (by decide) (by decide) (by unfold Clear;decide)
  have safe : Worlds.OldFenceSafe [10,8,5] 11 earlyFreshSuffix :=
    Worlds.already_fenced_old_names target.1 (by decide) (by decide) (by decide)
  have done := Worlds.Real.park_after_early_fence
    (Top:=[9]) (Mid:=[7,6]) (Λ:=[5,4,3]) (W:=earlyFreshOld)
    (H:=both₁₀) (B:=earlyFreshPrep) (D:=earlyFreshSuffix) (q:=earlyFreshCaller) (ψ:=bothLive) (s:=11)
    donor activePre h rfl (by decide) (by decide) prep (by unfold Tight OnRows;decide)
    target safe (by decide) w t (by decide) (by decide) (by decide)
    (fits_of_copy t.1 (by decide) (by decide)) early_live (by
      intro x m low
      have le := both_old_live m low
      unfold bothLive
      split_ifs <;> omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨nodeRow 8 11,by decide,by decide,by decide,by decide⟩,
    by unfold Tight OnRows;decide,done.1,done.2⟩

#print axioms early_parking_pays_non_tight_fresh_target
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
