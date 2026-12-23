import LogicUnity.CrossRepo.DotJointPinsAccumulationGapSide

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationSideHorizonTail

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open DotJointPinsAccumulationGapSide

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
variable {d a b h : Ω}
include hreg

/-- Near a cofinal starter, every sufficiently late predecessor reaching
it has the *same exact* greatest reach. It is not enough just to transport
an upper bound. Closure of reach at a cofinal left limit excludes a
cofinal supply of predecessors reaching even one step further. -/
theorem eventual_same_horizon (db : d < b) (C : ReachCofinal b b)
    (Top : IsGreatest {z | Reach b z} h) :
    ∃ q, q < b ∧ ∀ x, q < x → x < b → Reach x b → IsGreatest {z | Reach x z} h := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder h
  have bh := reach_le Top.1
  have Bound : ∃ q, q < b ∧ ∀ x, q < x → x < b → ¬Reach x k := by
    by_contra! Fail
    have CF : ReachCofinal b k := fun q qb => Fail _ qb
    exact K.lt.not_ge (Top.2 (CF.closed hreg db (bh.trans K.le)))
  obtain ⟨q,qb,Q⟩ := Bound
  refine ⟨q,qb,fun x qx xb R => ⟨reach_trans R Top.1,?_⟩⟩
  intro y V
  change Reach x y at V
  by_contra! hy
  exact Q _ qx xb (V.lower (xb.le.trans (bh.trans K.le)) (le_of_not_gt (K.2 hy)))

theorem pin_source_has_same_horizon_tail (P : PinnedFrom d b a)
    (Top : IsGreatest {z | Reach b z} h) :
    ∃ q, q < b ∧ ∀ z < b,
      ∃ x, max q z < x ∧ x < b ∧ Reach x b ∧ IsGreatest {y | Reach x y} h := by
  obtain ⟨q,qb,H⟩ := eventual_same_horizon hreg P.low P.cofinal Top
  refine ⟨q,qb,fun z zb => ?_⟩
  obtain ⟨x,Z,X,R⟩ := P.cofinal _ (max_lt qb zb)
  exact ⟨x,Z,X,R,H _ ((le_max_left _ _).trans_lt Z) X R⟩

#print axioms eventual_same_horizon
#print axioms pin_source_has_same_horizon_tail
end LogicUnity.CrossRepo.DotJointPinsAccumulationSideHorizonTail
