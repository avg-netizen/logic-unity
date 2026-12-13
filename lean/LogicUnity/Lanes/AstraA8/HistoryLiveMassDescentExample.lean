import LogicUnity.Lanes.AstraA8.HistoryLiveMassDescent
import LogicUnity.Lanes.AstraA8.HistoryUnboundedRelayPaletteExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide

def massLabels : List ℕ := [13,10,6,5,4,3]

def massTile : Pat := [paletteCopied]++Worlds.rootBuffer 17 2

/-- The literal control does activate an earlier
receipt 6, but it activates through a copied row.
Pure live count rises; the combined charge drops.
This is not an example of a failed semantic test. -/
theorem actual_internal_activation_spends_slot :
    rawStep (paletteArchive++[arityCaller₃]) 0=some (paletteArchive++massTile++[paletteRelay]) ∧
    Unbounded.liveLowerReceipts massLabels paletteArchive arityCaller₃=∅ ∧
    Unbounded.liveLowerReceipts massLabels (paletteArchive++massTile) paletteRelay={6} ∧
    paletteCopied∈spanRows (paletteArchive++massTile) paletteRelay ∧ 6∈paletteCopied.1 ∧
    Unbounded.liveMass massLabels paletteArchive arityCaller₃=3 ∧
    Unbounded.liveMass massLabels (paletteArchive++massTile) paletteRelay=2 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

#print axioms actual_internal_activation_spends_slot
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
