import LogicUnity.CrossRepo.JointPinsWellorderPieceFactors
import LogicUnity.CrossRepo.RoadRecoverApply

/-!
# RECOVER: the finite patterns of a mover are those of its reduced mover

Every mover `v` is `p ⋆ w` for a unique increasing `p` and a unique reduced `w`
(`Pieces.factor_along`, `factor_unique`; A-R2361). Reindexing by a nonidentity `p` is an
application, so by `app_observes_iff` it does not change the finite patterns shown on
arbitrary points.

* `along_observes`: `p ⋆ v` and `v` show the same finite patterns.
* `reduced_observes`: `v` shows the same finite patterns as its reduced mover.
-/

namespace LogicUnity.CrossRepo.RoadRecover

open LogicUnity.TrackA ZFSet Ordinal Order
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
open Horizon RealizeQiSource

universe u

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : (universeAlgebra ho).A)

/-- **Reindexing keeps the finite patterns.** -/
theorem along_observes {ι : Type} [Finite ι] (p : ℕ ↪o ℕ) (v : Self ho) {W : Set Code}
    (hW : W.Finite) (P : Pattern ι) :
    Observes (universeComp ho) (along z p v) W P ↔ Observes (universeComp ho) v W P := by
  by_cases e : (p : ℕ → ℕ) = id
  · rw [show along z p v = v from dif_pos e]
  · rw [along_ne z p e]
    exact app_observes_iff _ _ hW P

/-- **A mover shows the finite patterns of its reduced mover**, the unique `w` with all
positions essential and `v = p ⋆ w`. -/
theorem reduced_observes (v : Self ho) :
    ∃ p : ℕ ↪o ℕ, ∃ w : Self ho, Reduced z w ∧ along z p w = v ∧
      ∀ (ι : Type) [Finite ι] {W : Set Code}, W.Finite → ∀ P : Pattern ι,
        Observes (universeComp ho) v W P ↔ Observes (universeComp ho) w W P := by
  obtain ⟨p,w,r,e⟩ := factor_along z v
  refine ⟨p,w,r,e,fun ι _ W hW P => ?_⟩
  rw [← e]
  exact along_observes z p w hW P

end LogicUnity.CrossRepo.RoadRecover

#print axioms LogicUnity.CrossRepo.RoadRecover.along_observes
#print axioms LogicUnity.CrossRepo.RoadRecover.reduced_observes
