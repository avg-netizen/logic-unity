import LogicUnity.CrossRepo.DotEClosurePrincipalDesert
import LogicUnity.CrossRepo.JointPinsClosureTransfiniteEngine
import LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge

namespace LogicUnity.CrossRepo.DotEClosurePrincipalDesert

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsClosureWallLimit
open LogicUnity.CrossRepo.RoadClosureETwoPins
open LogicUnity.CrossRepo.RoadClosureEWalls
open LogicUnity.CrossRepo.GeminiClosureEWallTower (ClosedUnderD D D_eq D_pos reach_L_add_D)
open LogicUnity.CrossRepo.JointPinsClosureTransfiniteEngine
open LogicUnity.CrossRepo.JointPinsCoreHardWalls (reach_le)
open LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge

open scoped Ordinal

/-- At the global desert, every finite translated block drawn from below
the desert fits strictly below it. This is stronger than ClosedUnderD. -/
theorem desert_blocks {l A : O}
    (absorb : ∀ a<l,a+l=l)
    (cof : ∀ e<l, ∃ w,e≤w ∧ w<l ∧ Wall w)
    (none : ∀ t,l≤t → ¬ Wall t)
    (Al:A<l) :
    ∀ z<l, ∃ w,z<w+1 ∧ Wall w ∧ (w+1)+A<l := by
  intro z zl
  obtain ⟨p,zp,pl,W⟩ := cof z zl
  have pd : p+1<l := by
    by_contra h
    have eq : p+1=l := le_antisymm (Order.add_one_le_of_lt pl) (le_of_not_gt h)
    exact none _ eq.ge (wall_succ W (Order.covBy_add_one p))
  refine ⟨p,zp.trans_lt (lt_add_one p),W,?_⟩
  rw [←absorb _ pd]
  exact add_lt_add_right Al _

theorem desert_gt_D {l : O} (none : ∀ t,l≤t → ¬ Wall t) : D<l := by
  have W := wall_eps0_mul_omega_add_two
  rw [D_eq]
  exact lt_of_not_ge fun h => none _ h (wall_succ W (Order.covBy_add_one _))

theorem desert_closed {l : O}
    (cof : ∀ e<l, ∃ w,e≤w ∧ w<l ∧ Wall w)
    (none : ∀ t,l≤t → ¬ Wall t) : ClosedUnderD l := by
  have dl := desert_gt_D none
  refine ⟨D_pos.trans dl, fun z zl => ?_⟩
  obtain ⟨w,zw,W,room⟩ := desert_blocks (global_desert_absorb cof none) cof none dl z zl
  exact ⟨w,Order.le_of_lt_add_one zw,W,room⟩

/-- A Reach interval starting below the desert cannot cross it. -/
theorem reached_lt_desert {l a m : O}
    (cof : ∀ e<l, ∃ w,e≤w ∧ w<l ∧ Wall w)
    (al:a<l) (r:Reach a m) : m<l := by
  obtain ⟨w,aw,wl,W⟩ := cof a al
  by_contra h
  exact ((W.split r (wl.trans_le (le_of_not_gt h))).1).not_ge aw

/-- Strict comparison of reach lengths at the first global desert:
every closed-under-D earlier host can be copied as an entire relative
interval, and one further step is available at the desert. -/
theorem desert_exceeds_earlier_reach {l a r : O}
    (cof : ∀ e<l, ∃ w,e≤w ∧ w<l ∧ Wall w)
    (none : ∀ t,l≤t → ¬ Wall t)
    (al:a<l) (ha:ClosedUnderD a) (rp:0<r)
    (R:Reach a (a+r)) : Reach l (l+r+1) :=
  reach_of_blocks_transfinite ha (desert_closed cof none) rp R
    (desert_blocks (global_desert_absorb cof none) cof none (reached_lt_desert cof al R))

/-- In an actual desert below stage one the greatest reach offset strictly
dominates all earlier closed-under-D reach offsets. This is uniform in the
earlier ordinal and its entire transfinite reach. -/
theorem desert_max_gt_earlier {l a r : O}
    (lS:l<S)
    (cof : ∀ e<l, ∃ w,e≤w ∧ w<l ∧ Wall w)
    (none : ∀ t,l≤t → ¬ Wall t)
    (al:a<l) (ha:ClosedUnderD a) (rp:0<r)
    (R:Reach a (a+r)) : l+r < reachMaxE ordinal_omegaRegular l := by
  have rr := desert_exceeds_earlier_reach cof none al ha rp R
  exact (lt_add_one _).trans_le ((reachMaxE_isGreatest ordinal_omegaRegular lS).2 rr)

#print axioms desert_blocks
#print axioms desert_gt_D
#print axioms desert_closed
#print axioms reached_lt_desert
#print axioms desert_exceeds_earlier_reach
#print axioms desert_max_gt_earlier
end LogicUnity.CrossRepo.DotEClosurePrincipalDesert
