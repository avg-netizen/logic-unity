import LogicUnity.CrossRepo.JointPinsClosureClusterAdvance

/-!
# A failed restart forces the first cofinal family inside a moving interval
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

/-- The first point l with cofinal reach predecessors, inside the interval
of a moving nonsuccessor j which lies outside all earlier intervals. -/
structure InnerCluster (q d a p c t δ b r u w v j l : Ω) : Prop extends
    MovingBase hreg q d a p c t δ b r u w v j where
  lt : j < l
  inside_reach : Reach j l
  cofinal : ReachCofinal l l
  first_cofinal : ∀ z, u < z → z < l → ¬ReachCofinal z z
  roots : RootsBelow hreg q d a p c t δ b r u w v j

theorem ShieldedWindow.cluster (D : ShieldedWindow hreg q d a p c t δ b r u w v)
    (N : ∀ j l m, ¬ShieldedExit hreg q d a p c t δ b r u w v j l m) :
    ∃ j l, InnerCluster hreg q d a p c t δ b r u w v j l := by
  have X : ¬NoCluster u v := by
    intro Q
    obtain ⟨_,_,_,T⟩ := D.unclustered_exit hreg Q
    exact N _ _ _ T
  unfold NoCluster at X
  push Not at X
  obtain ⟨l,⟨g,V,H⟩,B⟩ := (@wellFounded_lt Ω _ _).has_min
    {l | u < l ∧ l ≤ v ∧ ReachCofinal l l} X
  have Y (z) (h : u < z) (s : z < l) (C' : ReachCofinal z z) :=
    B _ ⟨h,s.le.trans V,C'⟩ s
  obtain ⟨j,s,Z,R⟩ := first_reaching g
  have h := (reach_le R).lt_of_ne fun e => H.not_free g (e ▸ Z)
  have Q : NoCluster u j := fun _ b m => Y _ b (m.trans_lt h)
  have W := h.le.trans V
  obtain ⟨z,M,K,k⟩ : ∃ z, AnyMotion (o) d z ∧ z ≤ v ∧ j ≤ z := by
    by_contra! G
    obtain ⟨_,_,_,T⟩ := D.exit_below hreg Q W G Z
    exact N _ _ _ T
  have T : ActiveTo hreg d u v j := fun _ _ a => ⟨_,a.trans_le k,K,M⟩
  have A := D.roots hreg T fun _ b v => Q _ b v.le
  have F := no_step_of_reach R h
  have M' := ((A.lift hreg D Q Z W s F).terminal
    ((D.reach hreg).lower (s.le.trans k) K) k).pull_motion hreg k
      (Classical.choose_spec M) (D.motion.1.trans s)
  exact ⟨_,_,A.base hreg D Q W s F M',h,R,H,Y,A⟩

variable (D : InnerCluster hreg q d a p c t δ b r u w v j l)
include D

theorem InnerCluster.upper_lt : l < v :=
  D.cluster_lt hreg D.cofinal (D.roof.lt.trans D.lt) (D.capped hreg D.inside_reach)

theorem InnerCluster.inner_before (h : j < k) (s : k < l) : InnerControl j k :=
  D.inner hreg h (D.inside_reach.lower h.le s.le)
    fun _ b m => D.first_cofinal _ (D.roof.lt.trans b) (m.trans_lt s)

theorem InnerCluster.unbounded (h : k < l) :
    ∃ z, k < z ∧ j < z ∧ z < l ∧ Reach z l ∧ InnerControl j z := by
  obtain ⟨z,g,s,R⟩ := D.cofinal _ (max_lt h D.lt)
  have A := (le_max_right _ _).trans_lt g
  exact ⟨_,(le_max_left _ _).trans_lt g,A,s,R,D.inner_before hreg A s⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.cluster
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerCluster.upper_lt
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerCluster.inner_before
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerCluster.unbounded
