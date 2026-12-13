import LogicUnity.Lanes.AstraA8.HistoryArchiveGuardRootPadding
import LogicUnity.Lanes.AstraA8.HistoryRootPaddedWorldsExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open Unbounded.Example (P₆)

def paddedArchiveQuery : R := ([4,5,6,7,8,9],3)

theorem paddedArchiveQuery_row : RowAt 8 paddedArchiveQuery :=
  ⟨by unfold Increasing; decide,by decide,by decide,by decide,by unfold StepAllowed; decide⟩

/-- The same forbidden native row is found across
a root gap. The physical cutoff can be inside the
gap, not at the next mapped native owner. -/
theorem padded_archive_guard_with_virtual_cut :
    Unbounded.archiveDormantGuard ([3].map towerG) (∅ : Finset ℕ) (towerG 4)
      towerTarget (roleRow towerG paddedArchiveQuery)=
      Unbounded.archiveDormantGuard [3] ∅ 4 P₆ paddedArchiveQuery ∧
    Unbounded.archiveDormantGuard [3] ∅ 4 P₆ paddedArchiveQuery=false ∧
    Unbounded.leastQuietArchiveCut [3] ∅ 4 4 6 P₆=6 ∧
    Unbounded.leastQuietArchiveCut [3] ∅ 4 4 8 towerTarget=7 ∧ towerG 6=8 := by
  have W : Valid P₆ := valid_iff_syntax.mpr (by decide)
  have Z : Valid towerTarget := valid_iff_syntax.mpr (by decide)
  have e := Unbounded.root_padding_preserves_dormant_archive_guard
    (Δ:=[3]) (L:=∅) (b:=4) tower_shadow tower_padding W Z paddedArchiveQuery_row (by decide)
  exact ⟨by simpa using e,by decide,by decide,by decide,by decide⟩

#print axioms padded_archive_guard_with_virtual_cut
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
