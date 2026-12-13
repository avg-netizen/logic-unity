import LogicUnity.Lanes.AstraA8.HistoryUnboundedPassiveOldRead

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

def passiveMoving : R := ([3,5,6,7,8,9],3)
private def roots₇ := base++Worlds.rootBuffer 2 5
private def old₈ := roots₇++[passiveMoving]
def passiveArchive := old₈++Worlds.rootBuffer 8 3
def passiveCaller : R := ([3,5,9,10,12,13],3)
private def past := [7,6,5,4,3]
private def passiveOut :=
  passiveArchive++Worlds.rootBuffer 11 3++[([10,12,13,14,15,16],3)]

private theorem passive_real : Unbounded.Real past passiveArchive := by
  have v : Unbounded.Tape base := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have u : Unbounded.Real [] base := ⟨by decide,(ranked_iff_acc v.1).mp ⟨_,.zero (by decide)⟩⟩
  have z : Unbounded.Real past roots₇ := (Worlds.append_rootSlots v u 5).2
  have blk : Worlds.Block Unbounded.Tape past 8 [passiveMoving] :=
    Worlds.min_head_step_three_paid_block
      ⟨by change List.Pairwise (·<·) ([3,5,6,7,8,9] : List ℕ);decide,
        by decide,rfl,rfl,by unfold StepAllowed;decide⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by unfold Clear;decide)
  have cert : Unbounded.Real past old₈ :=
    z.extend Unbounded.policy blk ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have w : Unbounded.Tape old₈ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  exact (Worlds.append_rootSlots w cert 3).2.tail.tail.tail

/-- The moving six-wide inner row uses old head 3 as
a passive field and old source 5 internally. Copying
changes that field to the unsaved 10; nevertheless
there is no missing source and the whole write is
ranked without adding any receipt. -/
theorem passive_moved_head_need_not_be_saved :
    passiveMoving∈spanRows passiveArchive passiveCaller ∧
    3∈passiveMoving.1 ∧ act passiveCaller 3=10 ∧ 10∉past ∧
    ¬Missing past passiveArchive passiveCaller ∧
    M (passiveArchive++[passiveCaller])=some passiveOut ∧
    Ranked (passiveArchive++[passiveCaller]) ∧ Unbounded.Real past passiveOut := by
  have w : Unbounded.Tape passiveArchive := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v : Valid (passiveArchive++[passiveCaller]) := valid_iff_syntax.mpr (by decide)
  have no : ¬Missing past passiveArchive passiveCaller := by unfold Missing;decide
  have paid : Ranked (passiveArchive++[passiveCaller]) ∧
      M (passiveArchive++[passiveCaller])=some passiveOut ∧
      Unbounded.Tape passiveOut ∧ Unbounded.Real past passiveOut :=
    Unbounded.Real.simple_read_no_missing passive_real w v
      (by decide) (by decide) (by decide) (by decide) (by unfold Horizon;decide)
      (fits_of_copy v (by decide) (by decide)) (by unfold Simple;decide) no
  exact ⟨by decide,by decide,rfl,by decide,no,paid.2.1,paid.1,paid.2.2.2⟩

#print axioms passive_moved_head_need_not_be_saved
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
