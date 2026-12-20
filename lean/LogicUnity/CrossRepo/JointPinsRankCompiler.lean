import LogicUnity.CrossRepo.JointPinsRankElementary
import LogicUnity.CrossRepo.JointPinsRankProducts
import LogicUnity.CrossRepo.RealizeQiDecision
import LogicUnity.CrossRepo.RealizeQiWalk

/-!
# The compiler interpreted on elementary embeddings of a rank

The comparison algorithm decides equality of maps on all objects.
For every raw walk the trace gives actual elementary embeddings
realizing its rows, with the critical points computed by the table
indices.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon AppRibbonCopy RealizeLaverLists
variable (ho : IsSuccPrelimit o)

open LaverFBridge AppDyadicCritical RealizeQiSource RealizeAbstractTables
open LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RealizeQiTrace
variable (e : RankEmbedding o) (h : MovesObject e)
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
local notation "j" => generator ho e h
local notation "L" => leveled_of_F (rank_total (ho:=ho) e h)

noncomputable def programEmbedding (w : Code) : RankEmbedding o :=
  asEmbedding ho (RealizeQiSource.eval C j w)

theorem program_moves (w : Code) : MovesObject (programEmbedding ho e h w) :=
  asEmbedding_moves ho (RealizeQiSource.eval C j w)

theorem program_comp (s t : Code) (x : Space o) :
    programEmbedding ho e h (.comp s t) x =
      programEmbedding ho e h s (programEmbedding ho e h t x) := rfl

theorem program_eq (s t : Code) :
    programEmbedding ho e h s = programEmbedding ho e h t ↔
      RealizeQiSource.eval C j s = RealizeQiSource.eval C j t := by
  exact ⟨fun m => (allEmbeddings ho).injective (Subtype.ext m),congrArg (asEmbedding ho)⟩

theorem program_tables (s t : Code) :
    programEmbedding ho e h s = programEmbedding ho e h t ↔
      ∀ n, RealizeQiComparison.residue n s = RealizeQiComparison.residue n t :=
  (program_eq ho e h s t).trans (RealizeQiUniversality.equality L j (universeLaws ho) s t)

theorem program_decide (s t : Code) :
    RealizeQiDecision.same L s t = true ↔
    programEmbedding ho e h s = programEmbedding ho e h t :=
  (RealizeQiDecision.correct L j (universeLaws ho) s t).trans (program_eq ho e h s t).symm

theorem program_critical (w : Code) :
    (A).crit (RealizeQiSource.eval C j w) =
      RealizeAbstractTables.gamma A j (RealizeQiComparison.index L w) :=
  RealizeQiUniversality.critical L j (universeLaws ho) w

theorem program_action (w : Code) (i : ℕ) :
    programEmbedding ho e h w (levels o (RealizeAbstractTables.gamma A j i)) =
    levels o (RealizeAbstractTables.gamma A j
      (RealizeQiComparison.index L (.app w (RealizeQiComparison.numeral i)))) := by
  rw [←RealizeQiUniversality.action L j (universeLaws ho) w i]
  exact (point_index (RealizeQiSource.eval C j w).val _).symm

theorem program_walk {P Q : Pat} (v : Valid P) {ms : List ℕ}
    (run : walk rawStep P ms = some Q) :
    let W := trace P (source P) ms
    Realized C j Q W ∧ ∀ i, (interpret C j W).1 i =
      RealizeAbstractTables.gamma A j (RealizeQiComparison.index L (W.1 i)) :=
  ⟨walk_all C j v run,fun _ => program_critical ho e h _⟩


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.program_moves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.program_comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.program_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.program_tables
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.program_decide
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.program_critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.program_action
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.program_walk
