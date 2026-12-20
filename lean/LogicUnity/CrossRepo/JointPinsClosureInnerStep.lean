import LogicUnity.CrossRepo.JointPinsClosureChildBounds
import LogicUnity.CrossRepo.JointPinsClosureRecurrentActions

/-!
# Passing to a nested interval when its predecessor exists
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

/-- A controlled point above j has a nearest ancestor and a finite test
relative to that ancestor, supported through its own maximum reach. -/
def InnerControl (j x : Ω) :=
  ∃ p l, j ≤ p ∧ ReachParent p x ∧ IsGreatest {z | Reach x z} l ∧
    RootControl x x l ∧ RelativeBlock p x l

def AllBefore (j x : Ω) := ∀ z, j < z → z < x → InnerControl j z

theorem ReachParent.last (A : ReachParent p t) (h : j < t) (R : Reach j t) :
    j ≤ p := le_of_not_gt fun l => A.gap _ l h R

theorem AllBefore.tests (H : AllBefore j t) (A : ReachParent p t) (g : j ≤ p) :
    TestedBefore p t := by
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro h v
    rcases h.eq_or_lt with rfl|h
    · exact ⟨_,v,.base _⟩
    obtain ⟨q,l,_,B,R,_,M⟩ := H _ (g.trans_lt h) v
    have K := B.last h (A.reach.lower h.le v.le)
    have w := lt_of_not_ge fun u => A.gap y h v ((show Reach y l from R.1).lower v.le u)
    obtain ⟨r,s,T⟩ := ih _ B.lt K (B.lt.trans v)
    exact ⟨max r l,max_lt s w,(T.enlarge (le_max_left _ _)).trans
      (M.enlarge (le_max_right _ _))⟩

include hreg in
theorem RootControl.next_control (D : RootControl p b l) (R : IsGreatest {z | Reach p z} l)
    (A : ReachParent p t) (T : TestedBefore p t) (G : j ≤ p) : InnerControl j t := by
  rcases lt_or_ge b t with g|g
  · obtain ⟨r,Y,V⟩ := reach_subtop R A.reach
    have Q := D.lift_child A T g (R.2 A.reach)
    have W := D.child A T g V Y.1
    exact ⟨p,r,G,A,Y,W,W.child_test hreg A Q T Y⟩
  have H : p ⋖ t := by
    rcases D.step with e|e
    · exact (A.lt.not_ge (g.trans_eq e.symm)).elim
    exact (g.antisymm (le_of_not_gt (e.2 A.lt))) ▸ e
  refine ⟨p,t,G,A,⟨reach_refl _,?_⟩,⟨.inl rfl,reach_refl _,?_⟩,
    ((RelativeBlock.base _).enlarge H.le).next H le_rfl⟩
  · exact fun _ Z => le_of_not_gt fun m => no_step_of_reach Z m ⟨_,H⟩
  exact fun _ g v => (g.not_ge v).elim

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.AllBefore.tests
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.next_control
