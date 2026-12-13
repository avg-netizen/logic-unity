import LogicUnity.Lanes.AstraA8.HistoryUnboundedRelayPalette
import LogicUnity.Lanes.AstraA8.HistoryUnboundedRelayArityExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₅)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

def paletteNative : R := ([3,4,6,7],1)
def paletteDonor : R := ([4,5,7,8,9,10],3)
def paletteArchive : Pat :=
  P₅++[paletteNative]++Worlds.rootBuffer 6 2++[paletteDonor]++Worlds.rootBuffer 9 7
def paletteRelay : R := ([10,13,18,19,20,21],3)
def paletteCopied : R := ([6,10,17,18],1)
private def paletteStem := [paletteCopied]++Worlds.rootBuffer 17 2
def paletteReturn : R := ([6,19,24,25],1)

/-- At width eight the copied band itself can return
to an in-between head. This genuinely uses first
caller input zero, strictly earlier than the relay's
input one. It is not an old right-archive read. -/
theorem literal_wide_return_uses_earlier_palette :
    rawStep (paletteArchive++[arityCaller₃]) 0=some (paletteArchive++paletteStem++[paletteRelay]) ∧
    rawStep (paletteArchive++paletteStem++[paletteRelay]) 0=
      some (paletteArchive++paletteStem++Worlds.rootBuffer 19 4++[paletteReturn]) ∧
    History.needsTarget [6,5,4,3] paletteArchive arityCaller₃ ∧
    History.needsTarget [13,10,6,5,4,3] (paletteArchive++paletteStem) paletteRelay ∧
    hd arityCaller₃≤hd paletteCopied ∧ hd paletteCopied<hd paletteRelay ∧
    paletteCopied∉paletteArchive ∧
    hd paletteCopied∈Worlds.earlierHeadPalette arityCaller₃ 1 id ∧
    arity paletteRelay+(Worlds.earlierHeadPalette arityCaller₃ 1 id).toFinset.card=2 := by
  have v : Valid paletteArchive := valid_iff_syntax.mpr (by decide)
  have v₀ : Valid (paletteArchive++[arityCaller₃]) := valid_iff_syntax.mpr (by decide)
  have p : Valid (paletteArchive++paletteStem) := valid_iff_syntax.mpr (by decide)
  let V := spanRows paletteArchive arityCaller₃
  let Γ : List ℕ := [10,6,3]
  have fit := fits_of_copy v₀ (by decide : 3≤hd arityCaller₃) (by decide)
  have sup : OnRows (Dom arityCaller₃) V := fit.dom
  have mv : SparseMove Γ 17 (V.map (mapRow (act arityCaller₃))) id :=
    SparseMove.identity (by decide)
  have copy : paletteStem⊆V.map (mapRow (id∘act arityCaller₃)) := by decide
  have h := Worlds.arbitrary_width_return_palette_or_archive
    (r:=paletteRelay) (z:=paletteCopied) (i:=1) (rowAt_last v₀) (by decide) sup mv
    (by decide) (by decide) (by exact .inr (.inl (by decide))) v p copy
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have yes := h.resolve_right (fun e=>(by decide : paletteCopied∉paletteArchive)
    (List.mem_of_mem_drop e))
  exact ⟨by decide,by decide,⟨paletteDonor,by decide,by decide,by decide,by decide⟩,
    ⟨paletteCopied,by decide,by decide,by decide,by decide⟩,
    by decide,by decide,by decide,yes,by decide⟩

#print axioms literal_wide_return_uses_earlier_palette
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
