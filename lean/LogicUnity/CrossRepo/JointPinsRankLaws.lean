import LogicUnity.CrossRepo.JointPinsRankRight

/-!
# The algebra of strong self-maps of V at a limit ordinal

All four Laver laws hold for actual function equality.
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

abbrev Self := {a : (horizon ho).Arrow // Strong a.val}

noncomputable def universeAlgebra : EmbeddingAlgebra (Set.Iio o) where
  A := Self ho
  app x y := ⟨Horizon.dot x.val y.val,Strong.dot x.prop y.prop⟩
  act x := Horizon.index x.val
  crit x := firstMove x.val
  ld := fun x y z => Subtype.ext (Horizon.ld x.val y.val z.val)
  act_strictMono := fun x => Horizon.index_strict x.val
  crit_lt := fun x => first_lt x.val
  crit_fix := fun x _ => earlier x.val
  crit_app := fun x y => first_dot x.val y.val
  act_app := fun x y => index_dot x.val y.val

noncomputable def universeComp : ComposeLaws (universeAlgebra ho) where
  comp x y := ⟨compose x.val y.val,Strong.composed x.prop y.prop⟩
  act_comp x y := compose_act x.val y.val
  crit_comp x y := compose_crit x.val y.val

theorem universeLaws : Laver (universeAlgebra ho) (universeComp ho) where
  assoc := fun _ _ _ => rfl
  left x y z := Subtype.ext (compose_left x.val y.val z.val)
  right x y z := Subtype.ext (Strong.right x.prop y.val z.val)
  braid x y := Subtype.ext (compose_braid x.val y.val)

def generator (e : RankEmbedding o) (h : MovesObject e) : (universeAlgebra ho).A :=
  ⟨baseArrow ho e h,rank_strong ho e⟩


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.universeAlgebra
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.universeComp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.universeLaws
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.generator
