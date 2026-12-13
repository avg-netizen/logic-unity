import LogicUnity.Lanes.AstraA8.HistoryFreshRelayLiveRoom
import LogicUnity.Lanes.AstraA8.HistoryFreshRelayAncestorExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

private def firstBlock := shelfP₁.drop shelfArchive.length
private def nextBlock := shelfP₃.drop shelfP₂.length
private def lastPrefix : Pat := shelfP₃++[nodeRow 0 48]

/-- The four-call fixture spends two distinct actual
old donor slots. Unlike numerical width, the charge
counts only high rows, so the budget is 3 → 1 → 0. -/
theorem two_advances_spend_live_donors :
    Worlds.liveRightRoom 3 (cutHi shelfOuter) shelfArchive=3 ∧
    Worlds.liveRightRoom 3 (cutHi shelfMiddle) shelfP₂=1 ∧
    Worlds.liveRightRoom 3 (cutHi shelfLast) lastPrefix=0 ∧
    Worlds.liveRightRoom 3 (cutHi shelfMiddle) shelfP₂<
      Worlds.liveRightRoom 3 (cutHi shelfOuter) shelfArchive ∧
    Worlds.liveRightRoom 3 (cutHi shelfLast) lastPrefix<
      Worlds.liveRightRoom 3 (cutHi shelfMiddle) shelfP₂ := by
  have v : Valid shelfArchive := valid_iff_syntax.mpr (by decide)
  have p : Valid (shelfArchive++firstBlock) := valid_iff_syntax.mpr (by decide)
  have r : Valid (shelfArchive++firstBlock++[shelfRelay₁]) :=
    valid_iff_syntax.mpr (by decide)
  have out : Valid ((shelfArchive++firstBlock)++
      (spanRows (shelfArchive++firstBlock) shelfRelay₁).map (mapRow (act shelfRelay₁))) :=
    valid_iff_syntax.mpr (by decide)
  have v₂ : Valid shelfP₂ := valid_iff_syntax.mpr (by decide)
  have p₂ : Valid (shelfP₂++nextBlock) := valid_iff_syntax.mpr (by decide)
  have r₂ : Valid (shelfP₂++nextBlock++[shelfRelay₂]) :=
    valid_iff_syntax.mpr (by decide)
  have out₂ : Valid ((shelfP₂++nextBlock)++
      (spanRows (shelfP₂++nextBlock) shelfRelay₂).map (mapRow (act shelfRelay₂))) :=
    valid_iff_syntax.mpr (by decide)
  have h₁ : Worlds.liveRightRoom 3 (cutHi shelfMiddle) shelfP₂<
      Worlds.liveRightRoom 3 (cutHi shelfOuter) shelfArchive :=
    Worlds.affine_bounce_spends_live_room (t:=shelfReturn) v p r
      (by decide) (by decide) (by decide) out (by decide)
      (fits_of_copy r (by decide) (by decide)) (by decide) (by decide) (by decide)
  have h₂ : Worlds.liveRightRoom 3 (cutHi shelfLast) lastPrefix<
      Worlds.liveRightRoom 3 (cutHi shelfMiddle) shelfP₂ :=
    Worlds.affine_bounce_spends_live_room (t:=mapRow (act shelfRelay₁) shelfOlder)
      v₂ p₂ r₂ (by decide) (by decide) (by decide) out₂ (by decide)
      (fits_of_copy r₂ (by decide) (by decide)) (by decide) (by decide) (by decide)
  exact ⟨by decide,by decide,by decide,h₁,h₂⟩

#print axioms two_advances_spend_live_donors
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
