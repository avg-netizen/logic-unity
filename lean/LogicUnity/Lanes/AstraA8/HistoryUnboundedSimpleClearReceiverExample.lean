import LogicUnity.Lanes.AstraA8.HistoryUnboundedSimpleClearReceiver
import LogicUnity.Lanes.AstraA8.HistoryEarlyInteriorFenceExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₉)
set_option maxHeartbeats 4000000

private def keep := [11,10,9,8,7,6,5,4,3]
private def p₁₀ := P₉++[nodeRow 3 10]
private def p₁₁ := p₁₀++[nodeRow 0 11]
private def p₁₃ := p₁₁++Worlds.rootBuffer 11 2
private def p₁₅ := p₁₃++passiveTwoRows 14 13
private def p₁₇ := p₁₅++Worlds.rootBuffer 15 2
def internalWide : R := ([3,14,16,17,18,19],3)
def mixedReceiverArchive := p₁₇++[internalWide]
def mixedReceiverCaller : R := ([3,10,11,14,19,20],3)

private theorem mixedReal : Unbounded.Real keep mixedReceiverArchive := by
  have u₁₀ : Unbounded.Real [10,9,8,7,6,5,4,3] p₁₀ :=
    Worlds.Real.cons Unbounded.policy Unbounded.Example.paid (by decide)
      (Unbounded.simple_row (.inl (by decide)) (by unfold Clear;decide)) (by decide)
      ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have u₁₁ : Unbounded.Real keep p₁₁ :=
    (Worlds.append_rootSlots (W:=p₁₀)
      ⟨valid_iff_syntax.mpr (by decide),by decide⟩ u₁₀ 1).2
  have u₁₃ : Unbounded.Real keep p₁₃ :=
    (Worlds.append_rootSlots (W:=p₁₁)
      ⟨valid_iff_syntax.mpr (by decide),by decide⟩ u₁₁ 2).2.tail.tail
  have u₁₅ : Unbounded.Real (14::keep) p₁₅ :=
    Worlds.Real.cons Unbounded.policy u₁₃ (by decide)
      (passive_two_rows_block (by decide) (by decide) (by unfold Clear;decide)) (by decide)
      ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have u₁₇ : Unbounded.Real (17::16::14::keep) p₁₇ :=
    (Worlds.append_rootSlots (W:=p₁₅)
      ⟨valid_iff_syntax.mpr (by decide),by decide⟩ u₁₅ 2).2
  have cert : Worlds.Block Unbounded.Tape (17::16::14::keep) 18 [internalWide] :=
    Worlds.min_head_step_three_paid_block
      ⟨by change ([3,14,16,17,18,19] : List ℕ).Pairwise (·<·);decide,
        by decide,rfl,rfl,by unfold StepAllowed;decide⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by unfold Clear;decide)
  exact (u₁₇.extend Unbounded.policy cert
    ⟨valid_iff_syntax.mpr (by decide),by decide⟩).tail.tail.tail

/-- A Fresh target suffix with both a genuinely
moving internal width-six row and an unsaved passive
old head. Neither the Tight test nor the row-by-row
guard can certify the suffix in the old context.
The native simple-external Clear certificate pays
it, and the exact outer call is ranked. -/
theorem fresh_rank_from_non_tight_native_receiver :
    Unbounded.Real keep mixedReceiverArchive ∧
    History.needsTarget keep mixedReceiverArchive mixedReceiverCaller ∧
    ¬Tight keep 14 (mixedReceiverArchive.drop 13) ∧
    ¬Worlds.GuardedReceiverStem keep 14 (mixedReceiverArchive.drop 13) ∧
    Ranked (mixedReceiverArchive++[mixedReceiverCaller]) ∧
    M (mixedReceiverArchive++[mixedReceiverCaller])=some
      (mixedReceiverArchive++[nodeRow 14 19]) := by
  have w : Unbounded.Tape mixedReceiverArchive := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v : Valid (mixedReceiverArchive++[mixedReceiverCaller]) := valid_iff_syntax.mpr (by decide)
  have f := fits_of_copy v (by decide : 3≤hd mixedReceiverCaller) (by decide)
  have fresh : History.needsTarget keep mixedReceiverArchive mixedReceiverCaller :=
    ⟨nodeRow 3 10,by decide,by decide,by decide,by decide⟩
  have stage : Worlds.ReceiverStage keep 14 (mixedReceiverArchive.drop 13) :=
    .inr (.inl ⟨by unfold Simple;decide,by unfold Clear;decide⟩)
  have notGuard : ¬Worlds.GuardedReceiverStem keep 14 (mixedReceiverArchive.drop 13) := by
    intro h
    change Worlds.GuardedReceiverRow keep 14 (nodeRow 0 14) ∧
      Worlds.GuardedReceiverRow keep 15 ([13,14,15,16],1) ∧ _ at h
    rcases h.2.1.2 with low|same|wide
    · exact (by decide : ¬hd ([13,14,15,16],1)<3) low
    · exact (by decide : ¬hd ([13,14,15,16],1)=src ([13,14,15,16],1)) same
    exact (by decide : ¬([13,14,15,16] : List ℕ).length=6) wide.width
  have ok := Worlds.minimum_head_fresh_with_receiver_stages mixedReal w v
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Horizon;decide) f fresh
    ⟨fun _=>stage,fun no=>(no (by decide)).elim⟩
  exact ⟨mixedReal,fresh,by unfold Tight OnRows;decide,notGuard,ok,by decide⟩

#print axioms fresh_rank_from_non_tight_native_receiver
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
