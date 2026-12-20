import LogicUnity.CrossRepo.JointPinsClosureInnerTest
import LogicUnity.CrossRepo.JointPinsClosureRootBlock

/-!
# Transferring the finite test from the moving base to the interval it reaches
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
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

variable (D : MovingBase hreg q d a p c t δ b r u w v j)
include D

theorem MovingBase.last_reach : ∃ l, j < l ∧ IsGreatest {z | Reach j z} l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder j
  obtain ⟨l,R⟩ := bounded_reach_top (fun _ => D.capped hreg)
  exact ⟨l,H.lt.trans_le (R.2 (D.step_up hreg H)),R⟩

theorem MovingBase.inner (h : j < k) (R : Reach j k) (N : NoCluster j k) :
    InnerControl j k := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,H⟩ := exists_covBy_of_noMaxOrder j
  obtain ⟨l,_,Y⟩ := D.last_reach hreg
  exact (D.control hreg H Y.1).inner hreg Y h (Y.2 R) N

theorem MovingBase.inner_block (U : EarlierLifts hreg d u j)
    (g : j < l) (R : IsGreatest {z | Reach j z} l)
    (h : j ≤ k) (s : k ≤ l) (N : NoCluster j k) : BlockThrough d u k l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,H⟩ := exists_covBy_of_noMaxOrder j
  exact ((D.control hreg H R.1).test hreg R h s N).after (D.block hreg U g R)

omit D in
theorem NoCluster.sub (H : NoCluster u j) (A : u ≤ k) (B : l ≤ j) :
    NoCluster k l := fun _ g v => H _ (A.trans_lt g) (v.trans B)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingBase.last_reach
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingBase.inner
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingBase.inner_block
