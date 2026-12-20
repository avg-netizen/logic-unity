import LogicUnity.CrossRepo.JointPinsClosureChildTest
import LogicUnity.CrossRepo.JointPinsClosureTowerBoundary
import LogicUnity.CrossRepo.JointPinsClosureCofinal

/-!
# Existence of interval endpoints and nearest reach predecessors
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

include hreg in
theorem reach_parent_of_gap (T : Reach j t) (h : j < t) (N : ¬ReachCofinal t t) :
    ∃ p, j ≤ p ∧ ReachParent p t := by
  unfold ReachCofinal at N
  push Not at N
  obtain ⟨z,g,W⟩ := N
  obtain ⟨p,b,M⟩ := greatest_start hreg T (le_of_not_gt fun l => W j l h T) g.le
  refine ⟨p,b,M.1.1.trans_lt g,M.1.2,?_⟩
  intro y l k R
  exact l.not_ge (M.2 ⟨le_of_not_gt (fun w => W y w k R),R⟩)

theorem bounded_reach_top (H : ∀ z, Reach j z → z ≤ l) :
    ∃ t, IsGreatest {z | Reach j z} t := by
  let B := {b | ∀ z, Reach j z → z ≤ b}
  obtain ⟨t,T,K⟩ := (@wellFounded_lt Ω _ _).has_min B ⟨l,H⟩
  have A (z) (h : z < t) : ∃ v, z < v ∧ v ≤ t ∧ Reach j v := by
    have G : ¬∀ v, Reach j v → v ≤ z := fun g => K _ g h
    push Not at G
    obtain ⟨v,R,w⟩ := G
    exact ⟨v,w,T _ R,R⟩
  refine ⟨t,?_,fun _ m => T _ m⟩
  rcases (T _ (reach_refl _)).eq_or_lt with rfl|h
  · exact reach_refl _
  by_contra N
  apply N
  apply reach_right_limit h
  · intro z g
    obtain ⟨v,w,b,R⟩ := A _ g
    exact ⟨v,w,b.lt_of_ne fun e => N (e ▸ R)⟩
  intro z q g
  obtain ⟨v,w,_,R⟩ := A _ g
  exact R.lower q w.le

theorem reach_subtop (R : IsGreatest {z | Reach j z} l) (U : Reach j p) :
    ∃ t, IsGreatest {z | Reach p z} t ∧ t ≤ l := by
  have H (z) (T : Reach p z) : z ≤ l := R.2 (reach_trans U T)
  obtain ⟨t,T⟩ := bounded_reach_top H
  exact ⟨t,T,H _ T.1⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.reach_parent_of_gap
#print axioms LogicUnity.CrossRepo.JointPinsClosure.bounded_reach_top
#print axioms LogicUnity.CrossRepo.JointPinsClosure.reach_subtop
