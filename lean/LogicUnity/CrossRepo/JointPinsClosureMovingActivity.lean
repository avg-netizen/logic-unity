import LogicUnity.CrossRepo.JointPinsClosureMovingInherited

/-!
# Relative motions inside either remaining interval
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

def InteriorAction (a u v : Ω) :=
  ∃ s x y, u < x ∧ Motion a s x y ∧ y ⋖ s ∧ s < v

theorem MovingInterval.above_start (g : w < v) (M : Motion a l j k)
    (h : u ≤ j) (z : k < v) : u < j := by
  have A := age_predecessor (D.start hreg) D.step D.age g
  have N := D.band.far_output hreg D.stuck D.prior D.first D.motion D.low M h D.step
    (age_part hreg A le_rfl (h.trans M.1.le) z.le)
  exact h.lt_of_ne (fun e => N (e ▸ FiniteLayer.base _))

theorem MovingInterval.fault_action (N : EndpointFault a v) : InteriorAction a u v := by
  have g := D.fault_long hreg N
  rcases N with ⟨x,y,M,Z⟩|⟨x,y,s,M,Y,K,R⟩
  · haveI : NoMaxOrder Ω := hreg.noMaxOrder
    obtain ⟨l,H⟩ := exists_covBy_of_noMaxOrder y
    have V := (le_of_not_gt (H.2 M.hi)).lt_of_ne (fun e => Z (e ▸ H))
    have X := le_of_not_gt fun h => (D.below hreg M h).not_ge (D.step.le.trans g.le)
    exact ⟨_,_,_,D.above_start hreg g M X M.hi,M.trim H,H,V⟩
  have Z : u ≤ x := by
    by_contra! T
    have z := (D.immediate hreg M T).1
    exact D.no_age hreg z ((R.lower z.le (D.step.le.trans g.le)).param (M.lo.trans M.1))
  exact ⟨s,x,y,D.above_start hreg g M Z (Y.lt.trans K.lt),M,Y,K.lt⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.above_start
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.fault_action
