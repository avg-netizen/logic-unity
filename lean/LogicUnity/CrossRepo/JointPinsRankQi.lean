import LogicUnity.CrossRepo.JointPinsRankProducts
import LogicUnity.CrossRepo.RealizeTapeSupply
import LogicUnity.CrossRepo.RealizeTapePointwiseFormula
import LogicUnity.CrossRepo.RealizeTapePointwiseExact

/-!
# Qi tapes and freeness from a single rank embedding

All statements use the pure membership embedding at a limit stage.
Rankedness of unrestricted calls is a separate assertion from the
bounded accessibility statement here.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon
variable (ho : IsSuccPrelimit o)

open RealizeAbstractTables LaverFBridge AppDyadicCritical LaverDoughertyJech
local notation "B" => Horizon.algebra (horizon ho)


open LogicUnity.TrackA.Raw RawBLPWellFormed RealizeTapePointwise
open RealizeOrbitTapes RealizeTapeSupply

variable (e : RankEmbedding o) (h : MovesObject e)
local notation "z" => baseArrow ho e h

theorem rank_free (s t : LTerm) : applied z s = applied z t ↔ LDEq s t :=
  RealizeAbstractTables.free B z (leveled_of_F (rank_total (ho:=ho) e h)) s t

theorem rank_critical :
    Set.range ((B).crit ∘ applied z) = Set.range (RealizeAbstractTables.gamma B z) :=
  critical_image B z (leveled_of_F (rank_total (ho:=ho) e h))

theorem rank_acts (s : LTerm) (k : ℕ) :
    (B).act (applied z s) (RealizeAbstractTables.gamma B z k) =
      RealizeAbstractTables.gamma B z (action (leveled_of_F (rank_total (ho:=ho) e h)) s k) :=
  acts B z _ s k

include ho e h

theorem rank_orbit (P : Pat) (v : Valid P) : ∃ xs, OrbitTape P xs :=
  all_valid.mp (rank_total (ho:=ho) e h) P v

theorem rank_qi : AppReverseF.QiTotal :=
  RealizeTapeSupply.total (of_F (rank_total (ho:=ho) e h))

theorem rank_bounded {P : Pat} (v : Valid P) {m : ℕ} (p : 0 < m) :
    Acc (AppDyadicBoundedPaths.Move m) P :=
  bounded (of_F (rank_total (ho:=ho) e h)) v p

theorem rank_no_least : ¬ ∃ xs, Least Counter.tape xs :=
  Counter.no_least (leveled_of_F (rank_total (ho:=ho) e h))

theorem rank_binary (s : List Bool) :
    (∃ xs, Least (Binary.tape s) xs) ↔ Binary.test s = true :=
  Binary.least_iff (leveled_of_F (rank_total (ho:=ho) e h)) s


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_free
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_acts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_orbit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_qi
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_bounded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_no_least
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_binary
