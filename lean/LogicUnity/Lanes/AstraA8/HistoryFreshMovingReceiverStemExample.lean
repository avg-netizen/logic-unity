import LogicUnity.Lanes.AstraA8.HistoryFreshMovingReceiverStem
import LogicUnity.Lanes.AstraA8.HistoryFreshRelayReservoirExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₉)
set_option maxHeartbeats 3000000

private def keep₁₀ := 10::reservoirSaves
private def prefix₁₀ := P₉++[nodeRow 3 10]
def busyReceiver : Pat := [relayBrick 12,nodeRow 3 13]
def busyWorld := prefix₁₀++[nodeRow 0 11]++busyReceiver
def busyFresh : R := ([3,10,11,12,14,15],3)

private theorem brick_guard {Γ : List ℕ}
    (h : 3∈Γ) (s : 5∈Γ) (c : 7∈Γ) (y : 8∈Γ) (low : ∀ x∈Γ,3≤x) :
    Worlds.GuardedReceiverRow Γ 12 (relayBrick 12) := by
  refine ⟨?_,.inr (.inr ⟨?_,by decide,rfl,rfl,h,s,y,low⟩)⟩
  · intro r m x mx
    obtain rfl := List.mem_singleton.mp m
    change x∈[3,5,7,8,12,13] at mx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mx
    rcases mx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr (.inl h)
    · exact .inr (.inl s)
    · exact .inr (.inl c)
    · exact .inr (.inl y)
    · exact .inr (.inr (.inl (by decide)))
    exact .inr (.inr (.inl (by decide)))
  exact ⟨by change List.Pairwise (·<·) ([3,5,7,8,12,13] : List ℕ);decide,
    by decide,rfl,rfl,by unfold StepAllowed;decide⟩

private theorem busy_guard {Γ : List ℕ}
    (h : 3∈Γ) (s : 5∈Γ) (c : 7∈Γ) (y : 8∈Γ) (low : ∀ x∈Γ,3≤x) :
    Worlds.GuardedReceiverStem Γ 12 busyReceiver := by
  refine ⟨brick_guard h s c y low,⟨?_,.inl (by decide)⟩,trivial⟩
  intro r m x mx
  obtain rfl := List.mem_singleton.mp m
  change x∈[0,1,2,3,13,14] at mx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mx
  rcases mx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide)
  · exact .inl (by decide)
  · exact .inl (by decide)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (by decide)))
  exact .inr (.inr (.inl (by decide)))

private theorem from_upper : Worlds.GuardedReceiverStem keep₁₀ 11
    (busyWorld.drop (11-1)) := by
  change Worlds.GuardedReceiverRow keep₁₀ 11 (nodeRow 0 11) ∧
    Worlds.GuardedReceiverStem keep₁₀ 12 busyReceiver
  exact ⟨⟨by unfold Clear;decide,.inl (by decide)⟩,
    busy_guard (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- The target is genuinely missing; the receiving
suffix includes a moving six-wide call and actively
calls the old head. Dropping that old head fails even
Clear. Keeping it and certifying the two stages gives
an actual rank in the case the replacement cannot use. -/
theorem fresh_rank_with_busy_retained_receiver :
    Unbounded.Real keep₁₀ busyWorld ∧
    History.needsTarget keep₁₀ busyWorld busyFresh ∧
    ¬Unbounded.Real (Worlds.replacementSaves reservoirSaves busyFresh) busyWorld ∧
    Ranked (busyWorld++[busyFresh]) ∧
    M (busyWorld++[busyFresh])=some (busyWorld++[nodeRow 12 14]) := by
  have w : Unbounded.Tape busyWorld := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v : Unbounded.Tape (busyWorld++[busyFresh]) :=
    ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have pre : Unbounded.Real keep₁₀ prefix₁₀ :=
    Worlds.Real.cons Unbounded.policy Unbounded.Example.paid (by decide)
      (Unbounded.simple_row (.inl (by decide)) (by unfold Clear;decide)) (by decide)
      ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have ww : Unbounded.Tape (prefix₁₀++busyWorld.drop 10) := by
    simpa only [show prefix₁₀++busyWorld.drop 10=busyWorld from rfl] using w
  have up := pre.extend Unbounded.policy from_upper.block ww
  have u : Unbounded.Real keep₁₀ busyWorld := up
  have fit := fits_of_copy v.1 (by decide : 3≤hd busyFresh) (by decide)
  have fresh : History.needsTarget keep₁₀ busyWorld busyFresh :=
    ⟨nodeRow 3 10,by decide,by decide,by decide,by decide⟩
  have stage₂ : Worlds.GuardedReceiverStem (11::keep₁₀) 12 (busyWorld.drop (12-1)) :=
    busy_guard (by decide) (by decide) (by decide) (by decide) (by decide)
  have solved := Worlds.minimum_head_fresh_with_moving_receivers u w v.1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Horizon;decide) fit fresh
    ⟨fun h=>((by decide : 11∉keep₁₀) h).elim,fun _=>⟨from_upper,stage₂⟩⟩
  have refused := Worlds.replacement_suffix_old_head_blocker (Γ:=reservoirSaves) v.1
    (by decide) (by decide) (by decide) (t:=nodeRow 3 13) (by decide) (by decide)
  have iff := Worlds.step_three_replacement_iff_suffix (q:=busyFresh) (Γ:=reservoirSaves) u (by decide : hd busyFresh∈reservoirSaves)
    w v (by decide) (by decide) (by decide)
  exact ⟨u,fresh,fun h=>refused (iff.mp h).1,solved,by decide⟩

#print axioms fresh_rank_with_busy_retained_receiver
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
