-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeDownOpusObstruction; 21 of 184 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.ConeBuchholzNCardinal
import LogicUnity.CrossRepo.DotConeCompactRankEndpoint

/-! # ConeDownOpusObstruction

6 of the 23 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeDownOpusObstruction:
`L`, `H`, `Down`, `down_iff_all_levels`.
-/

namespace LogicUnity.CrossRepo.ConeDownOpusObstruction

open Ordinal

open LogicUnity.TrackA LogicUnity.TrackA.Raw

open LogicUnity.CrossRepo.DotBuchholzReference (level index level_sup)

open LogicUnity.CrossRepo.ConeBuchholzNCardinal

open LogicUnity.CrossRepo.DotConeOwnerComposition

private abbrev O := Ordinal.{0}

/-- Carlson's `n`-th cut level as an ordinal. -/
noncomputable abbrev L (n : ℕ) : O := index (level n)

/-- Height of the `m`-th fundamental compact dialogue. -/
noncomputable abbrev H (m : ℕ) : O := DotConeCompactRank.height (DotConeCompactRank.fundamentalTree m)

/-- The remaining half of `B = O`. -/
def Down : Prop := DotBuchholzReference.O ≤ DotConeCompactRank.Bheight

theorem L_lt_O (n : ℕ) : L n < DotBuchholzReference.O :=
  Ordinal.typein_lt_type _ _

/-- `O ≤ Bheight` iff every level lies strictly below some fundamental height. -/
theorem down_iff_all_levels : Down ↔ ∀ n, ∃ m, L n < H m := by
  constructor
  · intro h n
    have hlt : L n < DotConeCompactRank.Bheight := (L_lt_O n).trans_le h
    exact Ordinal.lt_iSup_iff.mp hlt
  · intro h
    unfold Down
    rw [level_sup]
    refine Ordinal.iSup_le fun n => ?_
    obtain ⟨m, hm⟩ := h n
    exact hm.le.trans (Ordinal.le_iSup (fun m => H m) m)

end LogicUnity.CrossRepo.ConeDownOpusObstruction
