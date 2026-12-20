import LogicUnity.CrossRepo.JointPinsClosureMovingDepth

/-!
# An interval at every finite stage of taking limit points of active inputs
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

def Cluster (A : Ω → Prop) : ℕ → Ω → Prop
  | 0, x => A x
  | n+1, x => A x ∧ ∀ y < x, ∃ z, y < z ∧ z < x ∧ Cluster A n z

theorem MovingInterval.active_of_bound (N : ¬AfterBound n u v) :
    ActiveInput hreg q d a p c t δ b r u := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  unfold AfterBound at N
  push Not at N
  obtain ⟨s,x,y,k,M,_,K,A,_⟩ := N
  obtain ⟨z,W⟩ := exists_covBy_of_noMaxOrder y
  have H := (le_of_not_gt (W.2 M.hi)).trans (A.le.trans K.le)
  have J := (le_of_not_gt (D.step.2 M.lo)).trans_lt (M.1.trans (M.hi.trans_le A.le))
  have g := J.trans K
  have T := through_head M.2 rfl (D.start hreg).le
  have P : Motion a s x y := T.relative_motion M.2 (i:=1) (by decide)
    ((D.start hreg).trans M.lo) M.1
  exact ⟨no_step_of_reach (show Reach u v from (D.top hreg g).1) (D.step.lt.trans g),
    _,_,D,z,x,y,M.lo,P.trim W,W,H⟩

theorem MovingInterval.cluster (N : ¬AfterBound n u v) :
    Cluster (ActiveInput hreg q d a p c t δ b r) n u := by
  induction n generalizing u w v with
  | zero => exact D.active_of_bound hreg N
  | succ n ih =>
    refine ⟨D.active_of_bound hreg N,?_⟩
    intro j h
    obtain ⟨z,l,s,g,k,_,R,_,B⟩ := D.drop_bound hreg N h
    exact ⟨_,g,k,ih R B⟩

theorem MovingInterval.fault_cluster (N : EndpointFault a v) :
    ∀ n, Cluster (ActiveInput hreg q d a p c t δ b r) n u :=
  fun n => D.cluster hreg (D.unbounded_fault hreg N n)

omit D in
theorem active_cluster_in_gap (gap : S < C) :
    ∃ q d a p t δ b r u w v, δ ≤ S ∧
      MovingInterval hreg q d a p t t δ b r u w v ∧ EndpointFault a v ∧
      (∀ n, ¬AfterBound n u v) ∧
      (∀ n, Cluster (ActiveInput hreg q d a p t t δ b r) n u) ∧
      ((v < t ∧ LimitPassage hreg a d v t δ) ∨ (v = t ∧ TopPassage d a u w t δ)) := by
  obtain ⟨q,d,a,p,t,δ,b,r,u,w,v,k,_,_,T,_,R⟩ := recurrent_failure_in_gap hreg gap
  have Z := T.common_fault hreg R
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,k,T,Z,T.unbounded_fault hreg Z,T.fault_cluster hreg Z,R⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.active_of_bound
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.cluster
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.fault_cluster
#print axioms LogicUnity.CrossRepo.JointPinsClosure.active_cluster_in_gap
