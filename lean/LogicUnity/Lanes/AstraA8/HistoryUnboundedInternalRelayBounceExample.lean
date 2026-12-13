import LogicUnity.Lanes.AstraA8.HistoryUnboundedInternalRelayBounce
import LogicUnity.Lanes.AstraA8.HistoryUnboundedRelayPaletteExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₅)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

def reboundDonor : R := ([3,4,5,6,7,8],2)
def reboundRelayDonor : R := ([5,6,8,9,10,11],3)
def reboundArchive : Pat :=
  P₅++[nodeRow 0 6,reboundDonor]++Worlds.rootBuffer 7 2++[reboundRelayDonor]++
    Worlds.rootBuffer 10 7
def reboundOuter : R := ([3,4,5,6,7,11,12,14,18,19],4)
def reboundRelay : R := ([12,14,19,20,21,22],3)
def reboundCopied : R := ([7,11,12,14,18,19],2)
private def reboundBand := [reboundCopied]++Worlds.rootBuffer 18 2
def reboundReturn : R := ([7,11,20,21,25,26],2)

/-- The internal return really regains an input:
arity 4 → 1 → 2 on two Fresh width-ten/six calls.
It is still strictly below the original source-index
budget of three, with no possible old archive origin
for its source/head stamp in this example. -/
theorem literal_internal_bounce_increases_relay_arity_only :
    rawStep (reboundArchive++[reboundOuter]) 0=
      some (reboundArchive++reboundBand++[reboundRelay]) ∧
    rawStep (reboundArchive++reboundBand++[reboundRelay]) 0=
      some (reboundArchive++reboundBand++Worlds.rootBuffer 20 4++[reboundReturn]) ∧
    History.needsTarget [7,6,5,4,3] reboundArchive reboundOuter ∧
    History.needsTarget [14,12,7,6,5,4,3] (reboundArchive++reboundBand) reboundRelay ∧
    arity reboundOuter=4 ∧ arity reboundRelay=1 ∧ arity reboundReturn=2 ∧
    arity reboundReturn<3 := by
  have v : Valid reboundArchive := valid_iff_syntax.mpr (by decide)
  have outer : Valid (reboundArchive++[reboundOuter]) := valid_iff_syntax.mpr (by decide)
  have put : Valid (reboundArchive++reboundBand) := valid_iff_syntax.mpr (by decide)
  let V := spanRows reboundArchive reboundOuter
  let Γ : List ℕ := [14,3]
  have fit := fits_of_copy outer (by decide : 3≤hd reboundOuter) (by decide)
  have support : OnRows (Dom reboundOuter) V := fit.dom
  have move : SparseMove Γ 18 (V.map (mapRow (act reboundOuter))) id :=
    SparseMove.identity (by decide)
  have copies : reboundBand⊆V.map (mapRow (id∘act reboundOuter)) := by decide
  have origin : Unbounded.ActualDonorOrigin (reboundArchive++reboundBand) reboundRelay
    (src reboundCopied) (hd reboundCopied) (stamp reboundCopied) :=
    ⟨reboundCopied,by decide,rfl,rfl,rfl⟩
  have e := Worlds.marked_return_loses_original_arity_or_archive (j:=3) (rowAt_last outer)
    (by decide) (by decide) support move (by decide) (.inr (.inl (by decide)))
    v put copies (by decide) (by decide) origin (by decide) (by decide) (by decide)
  have le := e.resolve_right (by decide :
    ¬∃ z∈reboundArchive.drop (cutLo reboundRelay-1),src z=src reboundCopied ∧
      hd z=hd reboundCopied ∧ stamp z=stamp reboundCopied)
  exact ⟨by decide,by decide,
    ⟨reboundRelayDonor,by decide,by decide,by decide,by decide⟩,
    ⟨reboundCopied,by decide,by decide,by decide,by decide⟩,
    by decide,by decide,by decide,le⟩

#print axioms literal_internal_bounce_increases_relay_arity_only
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
