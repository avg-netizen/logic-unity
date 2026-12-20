import LogicUnity.CrossRepo.JointPinsClosureMovingActiveBelow

/-!
# Reanchoring an endpoint fault at the moving input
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

theorem MovingInterval.reanchor (g : w < v) (M : Motion a l j k)
    (H : u ≤ j) (K : l ≤ v) :
    u < j ∧ Motion u l j k := by
  have J := D.above_start hreg g M H (M.hi.trans_le K)
  have h := (le_of_not_gt (D.step.2 J)).trans_lt (M.1.trans M.hi)
  have Q := D.fixed hreg g M.2 (K.trans_lt (D.upper.trans_lt D.stuck.base.bound))
    h (fun _ t => t.le.trans K) (i:=1) (by decide) (H.trans M.1.le)
  exact ⟨J,Q.relative_motion M.2 (i:=1) (by decide) J M.1⟩

theorem MovingInterval.anchored_fault (N : EndpointFault a v) : EndpointFault u v := by
  have g := D.fault_long hreg N
  rcases N with ⟨x,y,M,Z⟩|⟨x,y,s,M,Y,K,R⟩
  · have X := le_of_not_gt fun h => (D.below hreg M h).not_ge (D.step.le.trans g.le)
    exact .inl ⟨_,_,(D.reanchor hreg g M X le_rfl).2,Z⟩
  have H : u ≤ x := by
    by_contra! T
    have z := (D.immediate hreg M T).1
    exact D.no_age hreg z ((R.lower z.le (D.step.le.trans g.le)).param (M.lo.trans M.1))
  exact .inr ⟨_,_,_,(D.reanchor hreg g M H K.le).2,Y,K,R⟩

omit D in
include hreg in
theorem EndpointFault.unbounded (N : EndpointFault u v) (n : ℕ) :
    ¬AfterBound n u v := by
  intro T
  rcases N with ⟨x,y,M,Z⟩|⟨x,y,s,M,Y,K,R⟩
  · exact Z (T.immediate hreg M M.hi)
  exact T.reach_end hreg M K.lt le_rfl R

theorem MovingInterval.unbounded_fault (N : EndpointFault a v) (n : ℕ) :
    ¬AfterBound n u v := (D.anchored_fault hreg N).unbounded hreg n

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.reanchor
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.anchored_fault
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EndpointFault.unbounded
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.unbounded_fault
