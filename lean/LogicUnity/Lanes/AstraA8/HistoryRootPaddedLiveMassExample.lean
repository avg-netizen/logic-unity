import LogicUnity.Lanes.AstraA8.HistoryRootPaddedLiveMass
import LogicUnity.Lanes.AstraA8.HistoryArchiveGuardRootPaddingExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₆)
open Unbounded (liveMass liveLowerReceipts archiveMassGuard Tape)

def massStretch : ℕ→ℕ := stretchArchive 2 7
def massTape : Pat := rootRealization massStretch P₆

/-- The live receipt changes its physical label
from 3 to 4 without changing live mass. In the
unmarked check it still triggers the same archive
guard, so dilation is not a way to erase a debt. -/
theorem dilation_preserves_live_mass_and_bad_archive :
    liveLowerReceipts [3] P₆ paddedArchiveQuery={3} ∧
    liveLowerReceipts [4] massTape (mapRow massStretch paddedArchiveQuery)={4} ∧
    liveMass [4] massTape (mapRow massStretch paddedArchiveQuery)=
      liveMass [3] P₆ paddedArchiveQuery ∧
    archiveMassGuard [4] ∅ massTape [] (mapRow massStretch paddedArchiveQuery)=false := by
  have move : Move (P₆.length+1) massStretch :=
    ⟨stretchArchive_strict (by decide) (by decide),fun _=>stretchArchive_fix,stretchArchive_affine (by decide)⟩
  have v : Tape P₆ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have w := rootRealization_tape move.mono move.fix v
  have sh := rootRealization_shadow (P:=P₆) move.mono move.fix
  have root := rootRealization_padding (P:=P₆) (g:=massStretch)
  have e : roleRow massStretch paddedArchiveQuery=mapRow massStretch paddedArchiveQuery := by decide
  have mass := Unbounded.root_padding_preserves_live_mass (Γ:=[3]) sh root v.1 w.1
    paddedArchiveQuery_row (by decide) (by decide)
  rw [e] at mass
  have guard := Unbounded.archiveMassGuard_realization (Γ:=[3]) (L:=∅) (D:=[]) move
    v paddedArchiveQuery_row (by decide) (by decide)
  have a : archiveMassGuard [3] ∅ P₆ [] paddedArchiveQuery=false := by decide
  rw [a] at guard
  exact ⟨by decide,by decide,mass,by simpa [massTape,show massStretch 3=4 by decide] using guard⟩

#print axioms dilation_preserves_live_mass_and_bad_archive
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
