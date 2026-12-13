import LogicUnity.Lanes.AstraA8.HistoryRoleShadow
import LogicUnity.Lanes.AstraA8.HistoryStraddlingCopyExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
open Worlds.CleanMatchedDebtExample (tag)
open Unbounded.Example (P₆)
set_option maxHeartbeats 1000000

def spacing (x : ℕ) := if x≤2 then x else 2*x-2

theorem spacing_strict : StrictMono spacing := by
  intro x y xy
  unfold spacing
  split_ifs <;> omega

/-- Several distinct owner gaps are carried by one local
copy. The fresh output coordinate is computed from the
donor address's actual offset, not the native offset. -/
theorem nonuniform_role_copy :
    roleRow spacing tag=([4,6,8,14,18,19],2) ∧
    act (roleRow spacing tag) (spacing 3)=8 ∧
    act (roleRow spacing tag) (spacing 6)=20 ∧
    continueRole spacing (cutLo tag) 10 (act tag 3)=8 ∧
    continueRole spacing (cutLo tag) 10 (act tag 6)=20 := by
  have v : Valid (P₆++lateRows++[tag]) := valid_iff_syntax.mpr (by decide)
  have row : RowAt 10 tag := rowAt_last v
  have a := role_copy_action (x:=3) row spacing_strict (by
    intro _
    exact ⟨5,by decide⟩)
  have b := role_copy_action (x:=6) row spacing_strict (by
    intro no
    exact (show ¬6<cutLo tag by decide) no |>.elim)
  exact ⟨by decide,by decide,by decide,a.symm.trans (by decide),b.symm.trans (by decide)⟩

theorem role_at_actual_straddle :
    let g := continueRole (insertShift P₆ insertedMiddle) 5 10
    roleRow g (nodeRow 8 11)=nodeRow 9 12 ∧ roleRow g (nodeRow 0 12)=nodeRow 0 14 := by decide

#print axioms nonuniform_role_copy
#print axioms role_at_actual_straddle
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
