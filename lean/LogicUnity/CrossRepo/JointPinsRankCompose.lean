import LogicUnity.CrossRepo.JointPinsRankAction
import LogicUnity.CrossRepo.RealizeLaverEnvelope

/-!
# Composition of arrows on a ranked structure

Ordinary function composition is closed, has critical point the
minimum, acts associatively, and satisfies the left application law
and the braid law.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon AppRibbonCopy RealizeLaverLists

universe v w
variable {α : Type v} [LinearOrder α] [WellFoundedLT α] {M : Type w}
  {H : Horizon α M}

theorem moves_comp (a b : H.Arrow) : H.Moves (a.val ∘ b.val) := by
  refine ⟨firstMove b,fun t => ?_⟩
  have u : H.point (Horizon.index a (Horizon.index b (firstMove b))) = H.point (firstMove b) := by
    rw [point_index,point_index]
    exact t
  exact ((first_lt b).trans_le (Horizon.index_strict a).le_apply).ne'
    (H.point.injective u)

def compose (a b : H.Arrow) : H.Arrow :=
  ⟨a.val ∘ b.val,fun r x => (b.prop.1 r x).trans (a.prop.1 r (b.val ∘ x)),moves_comp a b⟩

theorem compose_act (a b : H.Arrow) (i) :
    Horizon.index (compose a b) i = Horizon.index a (Horizon.index b i) := by
  apply H.point.injective
  rw [point_index,point_index,point_index]
  rfl

theorem compose_crit (a b : H.Arrow) :
    firstMove (compose a b) = min (firstMove a) (firstMove b) := by
  refine le_antisymm (le_min (le_of_not_gt ?_) (le_of_not_gt ?_)) (le_of_not_gt ?_)
  · intro t
    have u := earlier _ t
    rw [compose_act] at u
    exact ((first_lt a).trans_le ((Horizon.index_strict a).monotone
      (Horizon.index_strict b).le_apply)).ne' u
  · intro t
    have u := earlier _ t
    rw [compose_act] at u
    exact ((first_lt b).trans_le (Horizon.index_strict a).le_apply).ne' u
  intro t
  obtain ⟨l,r⟩ := lt_min_iff.mp t
  have u := first_lt (compose a b)
  rw [compose_act,earlier b r,earlier a l] at u
  exact lt_irrefl _ u

noncomputable def composition (H : Horizon α M) : ComposeLaws (Horizon.algebra H) where
  comp := compose
  act_comp := compose_act
  crit_comp := compose_crit

theorem compose_left (a b c : H.Arrow) :
    Horizon.dot (compose a b) c = Horizon.dot a (Horizon.dot b c) := by
  apply Subtype.ext
  apply Product.unique (represented (compose a b) c)
  intro i r d
  rw [compose_act]
  exact represented a (Horizon.dot b c) _ _ (represented b c i r d)

theorem compose_braid (a b : H.Arrow) : compose a b = compose (Horizon.dot a b) a := by
  apply Subtype.ext
  exact funext fun x => ((represented a b).intertwine x).symm


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.moves_comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.compose_act
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.compose_crit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.composition
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.compose_left
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.compose_braid
