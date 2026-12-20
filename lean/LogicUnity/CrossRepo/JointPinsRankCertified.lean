import LogicUnity.CrossRepo.JointPinsRankLogical
import LogicUnity.CrossRepo.JointPinsRankCompiler
import LogicUnity.CrossRepo.JointPinsFullCriticalWalk

/-!
# Both native certificates and every completion on the actual levels

Every Qi walk can be interpreted directly by elementary embeddings
of the given rank. At a countably exhausted limit height the two row
certificates and all answers hold on the whole order of levels.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon AppRibbonCopy RealizeLaverLists
open LaverFBridge AppDyadicCritical RealizeQiSource RealizeAbstractTables
open LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RealizeQiTrace
variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
variable {P Q : Pat} {T : Deck} {ms : List ℕ}

theorem rank_joint : Critical.Joint (B:=A) z := by
  intro i k l
  rw [←Critical.cut z l]
  exact Strong.jointMover (a:=(Critical.jump (B:=A) z i k).val) (Critical.jump (B:=A) z i k).prop

theorem rank_signed : Critical.Signed (B:=A) z :=
  fun i k _ => Strong.rows (a:=(Critical.jump (B:=A) z i k).val) (Critical.jump (B:=A) z i k).prop

theorem rank_logical (w : Exhaustible o) : Critical.Logical (B:=A) z :=
  fun i k _ => Strong.elementaryFacts (a:=(Critical.jump (B:=A) z i k).val) (Critical.jump (B:=A) z i k).prop w

include z in
theorem levelled : Leveled :=
  leveled_of_F (rank_total (ho:=ho) (asEmbedding ho z) (asEmbedding_moves ho z))

theorem cert_rows (v : Valid P) (x : ℕ → Set.Iio o) (f : StrictMono x)
    (m : ∀ i, x i ∈ Set.range (RealizeAbstractTables.gamma A z)) :
    ReflectionCertificates.CleanRows.Cert (JointPins.system (Set.Iio o)) P x :=
  Critical.pins_cert (levelled z) (rank_joint z) v f m

theorem checked (w : Exhaustible o) (r : Realized C z P T) : Critical.Checked C z P T :=
  Critical.validates (levelled z) (rank_joint z) (universeLaws ho)
    (fun q => Strong.elementaryFacts (a:=(RealizeQiSource.eval C z q).val) (RealizeQiSource.eval C z q).prop w) r

theorem certified_walk (w : Exhaustible o) (v : Valid P) (r : walk rawStep P ms = some Q) :
    Critical.Checked C z Q (trace P (source P) ms) :=
  checked z w (walk_all C z v r)

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_joint
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_signed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_logical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.levelled
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.cert_rows
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.checked
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.certified_walk
