import LogicUnity.Lanes.AstraA8.UniversalPair

/-! Rank the literal second body over the retained frame, then
use the two frame tests for the original BO pattern. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableFrontier RawCallOrder
open RawMacroLeaves RawTransientClosure RawRelativeClosure RawUnderExact
open LogicUnity.Lanes.AstraA (Named.bo)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA7.Resumption (rt pt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames (action)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation (root_copy)
open Two
open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7 frame)
variable {h b c d e i j k n m : ℕ} {P U V W D S T E X Z : Pat} {f g : ℕ → ℕ}

theorem PairStage.over (s : PairStage P h j D c) :
    let i := c+(3+2*j)
    Ranked (newFrame P h D c j++body i (i+1) (i+2) (Floor.bare (j+1))) := by
  have hh := s.high
  have ad := s.address
  have a := s.lift.1
  have r := floor_pre a (show host P h++D <+: _ from
    ((((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..)).trans
      (List.prefix_append ..))) (by simp [host];omega)
  have g := AstraA9.under_floor _ r
  have d := enclosed_good hh (by omega) (by simp [host];omega) s.inside g.valid g.stable s.receiver
  have eq : newFrame P h D c j++body (c+(3+2*j)) (c+(3+2*j)+1) (c+(3+2*j)+2)
      (Floor.bare (j+1))=host P h++D++twinBody h (h+1) c (j+1) (j+1) := by
    simp only [twinBody,newFrame,frameAt,frame,runAt,show 1+2*(j+1)=3+2*j by omega,
      List.append_assoc]
  change Under Floor.F (newFrame P h D c j++_) at a
  dsimp only
  rw [eq] at a ⊢
  exact twin_rank hh ad s.size d s.start _ _ a

theorem over_frame : OverFrame := fun _ _ _ _ _ s _=>s.over

theorem bo_ranked : Ranked AstraA.Named.bo :=
  bo_frame_tests.mpr ⟨long_frame,over_frame⟩

theorem all_floor_insertions (n : ℕ) :
    Ranked (Floor.bare (n+1)) → Insertions (Floor.bare (n+1)) (5+2*n) :=
  over_frame_insertions.mp over_frame n

theorem under_bo_ranked (u : Under AstraA.Named.bo X) : Ranked X :=
  (under_rank (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) bo_ranked u).2.2

#print axioms PairStage.over
#print axioms over_frame
#print axioms bo_ranked
#print axioms all_floor_insertions
#print axioms under_bo_ranked
end LogicUnity.Lanes.AstraA8.Transform
