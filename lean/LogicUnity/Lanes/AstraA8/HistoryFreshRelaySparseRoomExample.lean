import LogicUnity.Lanes.AstraA8.HistoryFreshRelaySparseRoom
import LogicUnity.Lanes.AstraA8.HistoryFreshRelayAncestorExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private def ledgeNative : Pat :=
  [nodeRow 0 6,nodeRow 6 7]++(List.range 7).map (fun i=>nodeRow 0 (8+i))

private def ledgeShift (x : ℕ) : ℕ := if x<20 then x else x+1
def ledgeMove (x : ℕ) : ℕ := if x=12 then 99 else ledgeShift x
def ledgeArchive : Pat :=
  shelfArchive.take 19++[nodeRow 0 20]++(shelfArchive.drop 19).map (mapRow ledgeShift)
private def ledgeB : Pat := ledgeNative.map (mapRow (ledgeMove∘act shelfOuter))
def ledgeRelay : R := ([6,16,28,29,34,35],3)
def ledgeDonor : R := ([3,4,6,21,24,25],2)
def ledgeReturn : R := ([3,4,29,39,42,43],2)

private theorem ledgeNames_not_twelve {x : ℕ}
    (h : Names [16,6,3] 24 (ledgeNative.map (mapRow (act shelfOuter))) x) : x≠12 := by
  rintro rfl
  rcases h with a|a|a|⟨t,mt,mx⟩
  · omega
  · exact (by decide : 12∉[16,6,3]) a
  · omega
  exact (by decide : ∀ t∈ledgeNative.map (mapRow (act shelfOuter)),12∉t.1) _ mt mx

private theorem ledge_sparse :
    SparseMove [16,6,3] 24 (ledgeNative.map (mapRow (act shelfOuter))) ledgeMove := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro x l
    simp [ledgeMove,ledgeShift,show x≠12 by omega,show x<20 by omega]
  · intro d
    simp [ledgeMove,ledgeShift,show 24+d≠12 by omega,show ¬24+d<20 by omega]
    omega
  intro x y nx ny e
  simp only [ledgeMove,if_neg (ledgeNames_not_twelve nx),if_neg (ledgeNames_not_twelve ny),ledgeShift]
  split_ifs <;> omega

/-- An actual room of nine, not eight, is allowed.
The move is not globally increasing and the supported
block is not a subset of the original direct write.
The right donor and the smaller room of the wide
return still follow from the uniform theorem. -/
theorem sparse_room_with_unused_gap_and_reminted_row :
    ¬Monotone ledgeMove ∧
    ¬ledgeNative⊆spanRows shelfArchive shelfOuter ∧
    History.needsTarget [16,6,3] (ledgeArchive++ledgeB) ledgeRelay ∧
    ledgeDonor∈ledgeArchive.drop (cutLo ledgeRelay-1) ∧
    mapRow (act ledgeRelay) ledgeDonor=ledgeReturn ∧
    Worlds.rightRoom ledgeReturn<ledgeArchive.length+1-cutLo ledgeRelay ∧
    Worlds.rightRoom ledgeReturn=3 ∧ ledgeArchive.length+1-cutLo ledgeRelay=9 := by
  have v : Valid (shelfArchive++[shelfOuter]) := valid_iff_syntax.mpr (by decide)
  have tag := rowAt_last v
  have support : OnRows (Dom shelfOuter) ledgeNative := by
    intro t mt x mx
    have k := (by decide : ∀ t∈ledgeNative,∀ x∈t.1,x≤2 ∨ 6≤x) _ mt _ mx
    rcases k with l|r
    · exact (act_ren tag (by decide)).small _ l
    intro e
    have : cutLo shelfOuter=6 := by decide
    omega
  have vk : Valid ledgeArchive := valid_iff_syntax.mpr (by decide)
  have p : Valid (ledgeArchive++ledgeB) := valid_iff_syntax.mpr (by decide)
  have next : Valid (ledgeArchive++ledgeB++[ledgeRelay]) := valid_iff_syntax.mpr (by decide)
  have cut := Worlds.supported_sparse_advance_shrinks_room (t:=ledgeDonor)
    tag (by decide) support ledge_sparse (by decide) (by decide) vk p next
    (by decide) (by decide) (by decide) (by decide)
    (fits_of_copy next (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
  have eq : mapRow (act ledgeRelay) ledgeDonor=ledgeReturn := by decide
  have notMono : ¬Monotone ledgeMove := fun h=>
    (by decide : ¬ledgeMove 12≤ledgeMove 13) (h (by decide))
  have notSub : ¬ledgeNative⊆spanRows shelfArchive shelfOuter := fun h=>
    (by decide : nodeRow 6 7∉spanRows shelfArchive shelfOuter) (h (by decide))
  exact ⟨notMono,notSub,⟨ledgeDonor,by decide,by decide,by decide,by decide⟩,
    cut.1,eq,eq ▸ cut.2,by decide,by decide⟩

#print axioms sparse_room_with_unused_gap_and_reminted_row
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
