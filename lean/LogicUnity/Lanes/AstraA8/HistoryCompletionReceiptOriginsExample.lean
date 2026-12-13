import LogicUnity.Lanes.AstraA8.HistoryCompletionReceiptOrigins
import LogicUnity.Lanes.AstraA8.HistoryCompletedReadPrefixExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide Worlds

def completionArchive : Pat := control false

def completionOrdinary : Pat := completionArchive++[firstOrdinary]

def completionOldReceipts : List ℕ := [10,4,3]

def completionAddedReceipts : List ℕ := [10,8,7,4,3]

/-- The same literal M call has an ordinary tile
whose old support is already covered, but completion
injects two older names. Adding exactly those names
repairs the support seal; this does not by itself
certify the semantic Real payment tests. -/
theorem literal_completion_reopens_old_support :
    copied (completionArchive++[caller])=some completionOrdinary ∧
    M (completionArchive++[caller])=some (completionArchive++built) ∧
    names completionOrdinary firstOrdinary=[7,8] ∧
    TileOlderPaid completionOldReceipts completionOrdinary (completionArchive.length+1) ∧
    ¬TileOlderPaid completionOldReceipts (completionArchive++built) (completionArchive.length+1) ∧
    TileOlderPaid completionAddedReceipts (completionArchive++built) (completionArchive.length+1) := by
  have valid : Valid completionOrdinary := valid_iff_syntax.mpr (by decide)
  have stable : Stable completionArchive := (actual_packet_seam false).2.1
  have finishEq : finish completionOrdinary=completionArchive++built := by decide
  have orig : TileOlderPaid completionOldReceipts completionOrdinary (completionArchive.length+1) := by
    unfold TileOlderPaid
    decide
  have enlarged : TileOlderPaid completionAddedReceipts completionOrdinary (completionArchive.length+1) := by
    unfold TileOlderPaid
    decide
  have route : names (completionArchive++[firstOrdinary]) firstOrdinary=[7,8] := by decide
  refine ⟨by decide,by decide,route,orig,?_,?_⟩
  · rw [←finishEq]
    intro hasPaid
    have keep := (paid_tile_finish_iff (H:=completionArchive) (B:=[firstOrdinary]) valid stable orig).mp hasPaid
    have fail := keep firstOrdinary (by simp) (by decide) 7 (by rw [route]; decide) (by decide) (by decide)
    exact (by decide : 7∉completionOldReceipts) fail
  · rw [←finishEq]
    apply (paid_tile_finish_iff (H:=completionArchive) (B:=[firstOrdinary]) valid stable enlarged).mpr
    intro t mt _ x mx _ _
    obtain rfl := List.mem_singleton.mp mt
    rw [route] at mx
    exact (by decide : ∀ z∈([7,8] : List ℕ), z∈completionAddedReceipts) x mx

#print axioms literal_completion_reopens_old_support
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
