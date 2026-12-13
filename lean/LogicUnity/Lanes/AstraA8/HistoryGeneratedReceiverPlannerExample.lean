import LogicUnity.Lanes.AstraA8.HistoryGeneratedReceiverPlanner
import LogicUnity.Lanes.AstraA8.HistoryUnboundedExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₉)
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

private def s₁₀ := P₉++[nodeRow 8 10]
private def s₁₁ := s₁₀++[nodeRow 5 11]
def generatedPlanArchive := s₁₁++Worlds.rootBuffer 11 2
def generatedPlanCaller : R := ([5,8,12,13,14,15],3)
private def receiver₁₅ := generatedPlanArchive++Worlds.rootBuffer 13 2
private def receiver₁₆ := receiver₁₅++[nodeRow 14 16]
def generatedPlanTile := receiver₁₆++[nodeRow 13 17]
private def oldSaves := [13,12,11,10,9,8,7,6,5,4,3]

private theorem preReal : Unbounded.Real oldSaves generatedPlanArchive := by
  have u₁₀ : Unbounded.Real [10,9,8,7,6,5,4,3] s₁₀ :=
    Worlds.Real.cons Unbounded.policy Unbounded.Example.paid (by decide)
      (Unbounded.simple_row (.inl (by decide)) (by unfold Clear;decide)) (by decide)
      ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have u₁₁ : Unbounded.Real [11,10,9,8,7,6,5,4,3] s₁₁ :=
    Worlds.Real.cons Unbounded.policy u₁₀ (by decide)
      (Unbounded.simple_row (.inl (by decide)) (by unfold Clear;decide)) (by decide)
      ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  exact (Worlds.append_rootSlots (W:=s₁₁)
    ⟨valid_iff_syntax.mpr (by decide),by decide⟩ u₁₁ 2).2

/-- Asking to save 16 in the actual copied tile forces
a new 14 receipt first. All old receipts remain; the
least forward plan is [14,16], and both rank stages
are paid. This is a real dependency, not an inserted
later slot invented by the planner. -/
theorem generated_two_stage_schedule_is_paid :
    M (generatedPlanArchive++[generatedPlanCaller])=some generatedPlanTile ∧
    Unbounded.clearAugment generatedPlanTile oldSaves {16}=({14,16}:Finset ℕ) ∧
    ¬Clear oldSaves 16 (generatedPlanTile.drop 15) ∧
    Unbounded.AppendClearSchedule generatedPlanTile oldSaves {16} [14,16] ∧
    Worlds.Plan Unbounded.Tape generatedPlanTile oldSaves [14,16] ∧
    Unbounded.Real (16::14::oldSaves) generatedPlanTile := by
  have w : Unbounded.Tape generatedPlanArchive := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have t : Unbounded.Tape generatedPlanTile := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v : Valid (generatedPlanArchive++[generatedPlanCaller]) :=
    valid_iff_syntax.mpr (by decide)
  have fit := fits_of_copy v (by decide : 3≤hd generatedPlanCaller) (by decide)
  let D := spanRows generatedPlanArchive generatedPlanCaller
  have support : OnRows (available generatedPlanArchive generatedPlanCaller) D :=
    fun _ mt _ mx=>⟨fit.dom _ mt _ mx,.inr (.inl ⟨_,mt,mx⟩)⟩
  have move : SparseMove oldSaves 14 (D.map (mapRow (act generatedPlanCaller))) id :=
    SparseMove.identity (by decide)
  have raw := Worlds.step_three_paid_tile_older (K:=generatedPlanArchive) preReal
    (rowAt_last v) (by decide) (by decide) (by decide) (by decide) (by decide)
    support move rfl
  have floor : Worlds.TileOlderPaid oldSaves generatedPlanTile 14 := by
    change Worlds.TileOlderPaid (oldSaves.map id) generatedPlanTile 14 at raw
    simpa only [List.map_id] using raw
  have real₁₅ : Unbounded.Real (14::oldSaves) receiver₁₅ :=
    (Worlds.append_rootSlots w preReal 2).2.tail
  have real₁₆ : Unbounded.Real (16::14::oldSaves) receiver₁₆ :=
    Worlds.Real.cons Unbounded.policy real₁₅ (by decide)
      (Unbounded.simple_row (.inl (by decide)) (by unfold Clear;decide)) (by decide)
      ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have ready : Unbounded.Real (16::14::oldSaves) generatedPlanTile :=
    real₁₆.extend Unbounded.policy
      (Unbounded.simple_row (.inl (by decide)) (by unfold Clear;decide)) t
  have result := Worlds.generated_clear_schedule_or_rank_debt floor
    (by decide : ∀ x∈oldSaves,x<14) t ready.tail.tail
    (S:={16}) (by decide) (by decide)
  have eq : Unbounded.clearAugment generatedPlanTile oldSaves {16}=({14,16}:Finset ℕ) := by decide
  rw [eq] at result
  have b : ({14,16}:Finset ℕ).sort (·≤·)=[14,16] := by
    change ([14,16] : List ℕ).toFinset.sort (·≤·)=[14,16]
    exact (List.toFinset_sort (·≤·) (by decide : ([14,16] : List ℕ).Nodup)).mpr (by decide)
  rw [b] at result
  have plan : Worlds.Plan Unbounded.Tape generatedPlanTile oldSaves [14,16] :=
    (ready.tail.tail.plan_iff t.1 (clean_stable t.1 t.2) (by decide) (by decide)).mpr ready
  exact ⟨by decide,eq,by unfold Clear;decide,result.1,plan,ready⟩

#print axioms generated_two_stage_schedule_is_paid
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
