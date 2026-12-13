import LogicUnity.Lanes.AstraA8.HistoryStepThreeReplacement
import LogicUnity.Lanes.AstraA8.HistoryBufferedSelfReadExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
set_option maxHeartbeats 2000000

def oldHeadTargetTape := parked₇++[nodeRow 3 8]

/-- A single root suffix pays the exact step-three
replacement world. If the target is instead a node
calling old head 3, the same fitted donor survives but
that replacement world cannot satisfy Clear. -/
theorem active_replacement_has_exact_source_blocker :
    Ranked (parkedTape++[parkedQ]) ∧
    Worlds.Real Unbounded.Tape [8] (parkedTape++[nodeRow 8 9,nodeRow 0 10]) ∧
    Fits parkedQ (spanRows oldHeadTargetTape parkedQ) ∧
    ¬ Clear (Worlds.lowerSaved [4,3] parkedQ) (History.receiving parkedQ)
      (oldHeadTargetTape.drop (History.receiving parkedQ-1)) := by
  have tape : Unbounded.Tape (parkedTape++[parkedQ]) := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have w : Unbounded.Tape parkedTape := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have cert : Worlds.Block Unbounded.Tape (Worlds.lowerSaved [4,3] parkedQ)
      (History.receiving parkedQ) (parkedTape.drop (History.receiving parkedQ-1)) := by
    change Worlds.Block Unbounded.Tape [] 8 [nodeRow 0 8]
    exact Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)
  have recv := (Worlds.step_three_replacement_iff_suffix (Γ:=[4,3]) (q:=parkedQ)
    park_donor (by decide) w tape (by decide) (by decide) (by decide)).mpr cert
  have result := Worlds.Real.step_three_self_read (Γ:=[4,3]) (q:=parkedQ)
    park_donor (by decide) recv w tape (by decide) (by decide) (by decide)
    (fits_of_copy tape.1 (by decide) (by decide))
  have alt : Valid (oldHeadTargetTape++[parkedQ]) := valid_iff_syntax.mpr (by decide)
  exact ⟨result.1,result.2.2,fits_of_copy alt (by decide) (by decide),
    Worlds.replacement_suffix_old_head_blocker (Γ:=[4,3]) (t:=nodeRow 3 8)
      alt (by decide) (by decide) (by decide) (by decide) (by decide)⟩

#print axioms active_replacement_has_exact_source_blocker
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
