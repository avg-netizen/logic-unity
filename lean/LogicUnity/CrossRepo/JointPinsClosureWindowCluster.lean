import LogicUnity.CrossRepo.JointPinsClosureWindowExit

/-!
# At the first limit of moving inputs the reach lies between one and two steps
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

structure FirstCluster (q d a p c t δ b r u w v j : Ω) : Prop extends
    ShieldedWindow hreg q d a p c t δ b r u w v where
  within : j ≤ v
  acc : MotionAccum hreg d u j
  first_acc : ∀ z < j, ¬MotionAccum hreg d u z

variable (D : FirstCluster hreg q d a p c t δ b r u w v j)
include D

theorem FirstCluster.lt : u < j := D.acc.1

theorem FirstCluster.boundary (h : k < j) : ∃ x, k < x ∧ x < j := by
  obtain ⟨x,L,N,_⟩ := D.acc.2 _ h
  exact ⟨x,L,N⟩

theorem FirstCluster.earlier (g : u ≤ k) (h : k < j) :
    InputBlock d u k ∧ (u < k → EndsNext k) ∧ (u < k → ¬Step k → AnyMotion (o) d k) := by
  obtain ⟨x,m,l,w',M⟩ := D.acc.2 _ h
  exact D.isolated_chain hreg M (l.le.trans D.within)
    (fun _ g => D.first_acc _ (g.trans_lt l)) g m.le

theorem FirstCluster.roof : LiftableRoof u j :=
  D.lift_inside hreg (D.lt hreg) D.within (fun _ => D.boundary hreg)
    (fun _ i l => (D.earlier hreg i.le l).2.1 i)
    (fun _ i l => (D.earlier hreg i l).1)

theorem FirstCluster.reached : Reach u j :=
  (D.reach hreg).lower (D.lt hreg).le D.within

theorem FirstCluster.moving : AnyMotion (o) d j :=
  (D.roof hreg).flat.motion hreg (D.reached hreg) D.first.lo D.motion.1.le
    (D.lt hreg) D.acc.2

theorem FirstCluster.step_up (h : j ⋖ k) : Reach j k := by
  obtain ⟨_,M⟩ := D.moving hreg
  refine (next_iff h).mpr (mover_recurrent hreg D.stuck M
    (D.within.trans (D.upper hreg)) ?_)
  rintro ⟨x,W⟩
  obtain ⟨_,p,q⟩ := D.boundary hreg W.lt
  exact W.2 p q

theorem FirstCluster.two_cap (h : j ⋖ k) (p : k ⋖ l) (R : Reach j z') :
    z' ≤ l := by
  classical
  by_contra! g
  let F : Finset Ω := {u,j,k,l}
  have U : u ∈ F := by simp [F]
  have J : j ∈ F := by simp [F]
  have K : k ∈ F := by simp [F]
  have L : l ∈ F := by simp [F]
  have A := h.lt.trans (p.lt.trans g)
  obtain ⟨f,Q⟩ := E.respond R F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [(D.lt hreg).trans A,A,p.lt.trans g,g])
  have H : PosCopy j j F f := ⟨Q.mono,Q.fix,Q.bound,Q.keep⟩
  have Y := (Q.fix _ U (D.lt hreg)).symm.trans_lt (Q.mono _ U _ J (D.lt hreg))
  have V : Reach (f j) (f l) := H.keep _ _ _
    (R.lower (h.le.trans p.le) g.le) (fun _ _ => ⟨J,L⟩)
  exact (D.earlier hreg Y.le (Q.bound _ J)).2.1 Y
    (Q.mono _ J _ K h.lt) (Q.mono _ K _ L p.lt) V

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FirstCluster.earlier
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FirstCluster.roof
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FirstCluster.moving
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FirstCluster.step_up
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FirstCluster.two_cap
