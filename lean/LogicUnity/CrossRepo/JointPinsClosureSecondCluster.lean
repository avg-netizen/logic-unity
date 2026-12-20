import LogicUnity.CrossRepo.JointPinsClosureWindowSecondExit

/-!
# Moving inputs and reach at the first limit of limits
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

structure SecondCluster (q d a p c t δ b r u w v j : Ω) : Prop extends
    ShieldedWindow hreg q d a p c t δ b r u w v where
  within : j ≤ v
  second : SecondLimit u j
  least_limit : ∀ z < j, ¬SecondLimit u z
  active : ActiveTo hreg d u v j

variable (D : SecondCluster hreg q d a p c t δ b r u w v j)
include D

theorem SecondCluster.lt : u < j := D.second.1

theorem SecondCluster.earlier (g : u ≤ k) (h : k < j) :
    InputBlock d u k ∧ (u < k → EndsNext k) ∧ (u < k → ¬Step k → AnyMotion (o) d k) := by
  obtain ⟨x,m,l,w',M⟩ := D.active _ g h
  have T := D.through_limits hreg M l g m.le (fun _ p => D.least_limit _ (p.trans_lt h))
  exact ⟨T.1,fun i => before_second_ends i (D.least_limit _ h),T.2⟩

theorem SecondCluster.boundary (h : k < j) :
    ∃ x, k < x ∧ u < x ∧ x < j ∧ ¬Step x ∧ AnyMotion (o) d x := by
  obtain ⟨x,i,l,H⟩ := D.second.2 _ (max_lt h (D.lt hreg))
  obtain ⟨g,s⟩ := max_lt_iff.mp i
  exact ⟨_,g,s,l,H,(D.earlier hreg s.le l).2.2 s H⟩

theorem SecondCluster.roof : LiftableRoof u j :=
  D.lift_inside hreg (D.lt hreg) D.within
    (fun _ g => let ⟨_,p,_,q,_⟩ := D.boundary hreg g
                ⟨_,p,q⟩)
    (fun _ i l => (D.earlier hreg i.le l).2.1 i)
    (fun _ i l => (D.earlier hreg i l).1)

theorem SecondCluster.reached : Reach u j :=
  (D.reach hreg).lower (D.lt hreg).le D.within

theorem SecondCluster.moving : AnyMotion (o) d j := by
  refine (D.roof hreg).flat.motion hreg (D.reached hreg) D.first.lo D.motion.1.le
    (D.lt hreg) ?_
  intro z g
  obtain ⟨_,h,_,l,_,M⟩ := D.boundary hreg g
  exact ⟨_,h,l,M⟩

theorem SecondCluster.step_up (h : j ⋖ k) : Reach j k := by
  obtain ⟨_,M⟩ := D.moving hreg
  refine (next_iff h).mpr (mover_recurrent hreg D.stuck M
    (D.within.trans (D.upper hreg)) ?_)
  rintro ⟨x,W⟩
  obtain ⟨_,p,_,q,_⟩ := D.boundary hreg W.lt
  exact W.2 p q

theorem SecondCluster.capped (R : Reach j k) : k ≤ v :=
  D.level.blocks ((JointPinsCoreHardWalls.reach_trans (D.reached hreg) R).param
    (D.start hreg)) (D.up hreg).le

theorem SecondCluster.step_inside (h : j ⋖ k) : k ≤ v :=
  D.capped hreg (D.step_up hreg h)

theorem SecondCluster.two_cap (h : j ⋖ k) (p : k ⋖ l) (R : Reach j z') :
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
  have Y := (Q.fix _ U (D.lt hreg)).symm.trans_lt (Q.mono _ U _ J (D.lt hreg))
  have V : Reach (f j) (f l) := Q.keep _ _ _
    (R.lower (h.le.trans p.le) g.le) (fun _ _ => ⟨J,L⟩)
  exact (D.earlier hreg Y.le (Q.bound _ J)).2.1 Y
    (Q.mono _ J _ K h.lt) (Q.mono _ K _ L p.lt) V

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.earlier
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.roof
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.moving
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.step_inside
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.two_cap
