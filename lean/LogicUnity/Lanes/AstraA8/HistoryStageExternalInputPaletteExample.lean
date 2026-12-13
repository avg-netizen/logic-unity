import LogicUnity.Lanes.AstraA8.HistoryStageExternalInputPalette
import LogicUnity.Lanes.AstraA8.HistoryUnboundedRelayArityExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

def paletteOldReceipts : List ℕ := [13,10,6,5,4,3]
def paletteGeneratedReceipts : List ℕ := [18,17]

/-- A literal width-eight read has the two predicted
old input labels at source 13. Adding generated
receipts does not alter that palette. At generated
source 18 only the earlier generated receipt, 17,
joins the three old targets. This is an exact support
control, not an example of unranked Clean behavior. -/
theorem actual_external_palette_counts_by_source :
    rawStep (arityArchive++[arityCaller₃]) 0=some (arityP₂++[arityCaller₂]) ∧
    inputs arityCaller₂=[6,10] ∧ src arityCaller₂=13 ∧
    Worlds.generatedInputPalette paletteOldReceipts paletteGeneratedReceipts arityCaller₃ id 17 13={6,10} ∧
    Worlds.generatedInputPalette paletteOldReceipts paletteGeneratedReceipts arityCaller₃ id 17 18={6,10,13,17} ∧
    10∈Worlds.oldCallerPalette paletteOldReceipts arityCaller₃ id := by
  let V := spanRows arityArchive arityCaller₃
  have v : Valid (arityArchive++[arityCaller₃]) := valid_iff_syntax.mpr (by decide)
  have fit := fits_of_copy v (by decide : 3≤hd arityCaller₃) (by decide)
  have ren : SparseMove paletteOldReceipts 17 (V.map (mapRow (act arityCaller₃))) id :=
    SparseMove.identity (by decide)
  have h := Worlds.mapped_paid_old_name_palette (x:=10) (r:=arityCaller₂) (rowAt_last v)
    fit.dom ren (by decide) (by decide) (by decide) (by decide)
  exact ⟨by decide,by decide,by decide,by decide,by decide,h⟩

#print axioms actual_external_palette_counts_by_source
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
