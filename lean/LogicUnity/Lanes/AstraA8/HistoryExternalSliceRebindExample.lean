import LogicUnity.Lanes.AstraA8.HistoryExternalSliceRebind
import LogicUnity.Lanes.AstraA8.HistoryPacketReturnExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide

def otherQueried : Pat := (control true).take 7++[testedDonor]++(control true).drop 8
def HOld : Pat := queried.take 10
def KOld : Pat := otherQueried.take 10
def VNew : Pat := queried.drop 10++built.take 2

/-- The actual second moving read is wholly old in both frames.
They disagree at predecessor 7, a name used by the donor, but
the read slices and actual completion routes still match. -/
theorem external_slice_rebind_control :
    cutHi returning≤HOld.length ∧ predecessor HOld 7≠predecessor KOld 7 ∧
    Raw.case (HOld++VNew++[returning])=.M ∧
    ∃ D,M (HOld++VNew++[returning])=some (HOld++D) ∧
      M (KOld++VNew++[returning])=some (KOld++D) := by
  have hlen : HOld.length=KOld.length := rfl
  have F : Ren HOld.length KOld.length (fun _=>True) id :=
    ⟨by decide,hlen.le,(by simp),(by simp),(by simp),(by intro x _;simp [hlen]),fun _ _ h=>h⟩
  have idRow : mapRow id=id := by funext t;simp [mapRow]
  have n : Valid (HOld++VNew++[returning]) := valid_iff_syntax.mpr (by decide)
  have rc : Valid (KOld++VNew++[returning]) := valid_iff_syntax.mpr (by decide)
  have ss : Stable HOld := RawStableFrontier.stable_prefix n
    (RawStableSweep.M_stabilizes queried_seam_failure_is_quiet.1 (by decide : M (queried++[caller])=some (HOld++VNew++[returning])))
    ((List.prefix_append ..).trans (List.prefix_append ..))
  have tt : Stable KOld := RawStableFrontier.stable_prefix rc
    (RawStableSweep.M_stabilizes (valid_iff_syntax.mpr (by decide) : Valid (otherQueried++[caller]))
      (by decide : M (otherQueried++[caller])=some (KOld++VNew++[returning])))
    ((List.prefix_append ..).trans (List.prefix_append ..))
  have r : ∀ u∈VNew++(spanRows (HOld++VNew) returning).map (mapRow (act returning)),
      suitable u.1=true → names (HOld++(VNew++(spanRows (HOld++VNew) returning).map (mapRow (act returning)))) u=
      names (KOld++(VNew++(spanRows (HOld++VNew) returning).map (mapRow (act returning)))) u := by
    decide
  have actualRoutes : DemandedRoutes HOld KOld (fun _=>True) id
      (VNew++(spanRows (HOld++VNew) returning).map (mapRow (act returning))) := by
    intro u m awake
    simp only [idRow,List.map_id,id_eq]
    exact ⟨by simp,(r _ m awake).symm⟩
  have comm := matched_slice_M F n (by simpa only [idRow,List.map_id,id_eq] using rc)
    ss tt (by simp [OnRows]) (by decide) (by simp [OnRows])
    (by simp only [idRow,List.map_id,id_eq];decide)
    (by simp only [idRow,List.map_id,id_eq];exact fits_of_copy rc (by decide) (by decide))
    actualRoutes
  obtain ⟨D,e,g,_⟩ := comm
  exact ⟨by decide,by decide,by decide,D,e,by simpa only [idRow,List.map_id,id_eq] using g⟩

#print axioms external_slice_rebind_control
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
