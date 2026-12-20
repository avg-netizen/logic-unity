import LogicUnity.CrossRepo.JointPinsClosureRootLast
import LogicUnity.CrossRepo.JointPinsClosureChildBounds

/-!
# Excluding a whole earlier interval using its endpoint and the next point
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
variable (D : ControlledBase hreg q d a p c t δ b r u w v j)
include D

theorem ControlledBase.top_reach : ∃ l, j < l ∧ IsGreatest {z | Reach j z} l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder j
  obtain ⟨l,R⟩ := bounded_reach_top (fun _ => D.capped hreg)
  exact ⟨l,H.lt.trans_le (R.2 (D.step_up hreg H)),R⟩

theorem ControlledBase.last_relative (g : j < l) (R : IsGreatest {z | Reach j z} l) :
    RelativeBlock j l l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder j
  exact (D.control hreg H R.1).last_test hreg
    (D.first.lo.trans (D.motion.1.trans D.roof.lt)) (le_of_not_gt (H.2 g)) R

theorem ControlledBase.stop (X : Reach j k) (Y : ∀ z, u < z → Reach z k → j ≤ z)
    (R : IsGreatest {z | Reach j z} l) (G : j < l) (L : l ⋖ s') (V : s' ≤ t)
    (W : s' < z') : StopsAt hreg d a p u w k z' := by
  classical
  obtain ⟨A,B,T⟩ := D.last_relative hreg G R
  let F := {j,l,s'} ∪ A
  refine ⟨F,?_,?_⟩
  · intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [G.trans (L.lt.trans W),L.lt.trans W,W,(B _ m).trans_lt (L.lt.trans W)]
  intro b E f I P O D' A' _ U W' m h Z
  have J : j ∈ E := I (by simp [F])
  have B' : l ∈ E := I (by simp [F])
  have H : s' ∈ E := I (by simp [F])
  have K := (D.skips hreg P O D' A' U W' (m.trans (D.capped hreg X)) h).1
  have g := Y _ K Z
  have L' := T _ (fun _ a => I (by simp [F,a])) _ _ _ P
    (g.trans (P.mono _ D' _ J (D.motion.1.trans D.roof.lt)).le)
  have Q : Reach (f d) (f s') := P.keep _ _ _
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower
      ((D.motion.1.trans (D.roof.lt.trans (G.trans L.lt))).le) V) (fun _ _ => ⟨D',H⟩)
  have R' := (show Reach j l from R.1).lower g ((reach_le Z).trans (R.2 X))
  exact (L'.trans_lt (P.mono _ B' _ H L.lt)).not_ge (R.2 (reach_trans R' Q))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.top_reach
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.last_relative
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.stop
