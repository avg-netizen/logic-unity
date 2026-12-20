import LogicUnity.CrossRepo.JointPinsClosureMovingLimitPass

/-!
# A failed action test below the last limit is witnessed at the earlier level
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}

variable (D : MovingInterval hreg q d a p c t δ b r u w v)
include D

theorem MovingInterval.closed_to_limit (Z : LayerEnd v j) (k : j ≤ c)
    (H : ClosedActions a v) : OpenActions a j := by
  have B := D.blocks hreg (Z.lt.trans_le (k.trans D.band.high))
  have small {s x y : Ω} (M : Motion a s x y) (g : s < j) : x ≤ v := by
    by_contra! T
    have L := (Z.all x ((M.1.trans M.hi).trans g)).resolve_left T.not_gt
    exact M.1.not_ge ((D.tail_level hreg L).blocks (age_motion M) le_rfl)
  constructor
  · intro s x y M g
    exact H.immediate _ _ _ M (le_of_not_gt (B _ _ _ M (small M g)))
  intro s x y z M h k R
  have L : s ≤ v := le_of_not_gt (B _ _ _ M (small M (h.trans k)))
  exact H.stop _ _ _ _ M h (D.level.blocks (R.param (M.lo.trans M.1)) (M.hi.le.trans L)) R

theorem MovingInterval.limit_endpoint (Z : LayerEnd v j) (k : j ≤ c)
    (N : ¬OpenActions a j) :
    (∃ x y, Motion a v x y ∧ ¬y ⋖ v) ∨
    (∃ x y s, Motion a s x y ∧ y ⋖ s ∧ s ⋖ v ∧ Reach y v) :=
  (D.open_actions hreg).endpoint (fun h => N (D.closed_to_limit hreg Z k h))

theorem MovingInterval.at_end (H : v = t) (k : v ≤ c) : w < v ∧ c = t := by
  refine ⟨D.age.le.lt_of_ne ?_,le_antisymm D.band.high (H.ge.trans k)⟩
  intro e
  have N : NoOver a v := fun _ _ _ M l h => e.not_lt (D.crossing hreg M l h).1
  have G := D.guard hreg k
  have T : ControlledEnd hreg q d a p c t δ u w v :=
    ⟨D.band,D.stuck,D.prior,D.least,D.first,D.start hreg,D.step,D.motion,
      fun _ M z => D.last hreg M ((z.trans D.band.high).trans_eq H.symm),
      D.age.le,D.upper,fun h => (h.not_ge k).elim,D.level,G,
      fun e s y i => D.guard_hold hreg le_rfl D.upper (fun _ g => g.le.trans k) N G e s y i⟩
  exact (T.total hreg).2.restart.upper.ne H

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.closed_to_limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.limit_endpoint
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.at_end
