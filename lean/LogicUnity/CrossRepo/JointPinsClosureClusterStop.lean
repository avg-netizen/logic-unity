import LogicUnity.CrossRepo.JointPinsClosureClusterEnd

/-!
# Four test points control displacement into the first moving accumulation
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
theorem RowGuard.endPin (D : RowGuard d j t δ) (U : QuietObstruction q d t δ)
    (g : d < j) (b : j ≤ t) : EndPin j := by
  intro w k l T h _
  have V := U.base.top.2 (reach_trans
    (Reach.lower U.base.top.1 (U.limit.1.trans g).le b) T.reach)
  exact (D.no_direct hreg U g h V T).elim

include hreg in
/-- Include two successors. A displacement into an earlier moving start
would produce a direct pin there with a point still reached above its roof. -/
theorem ChainStop.of_endPin (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d j) (K : j ⋖ k) (A : k ⋖ a) (V : a ≤ t) (W : a < c)
    (N : ∀ v, p < v → Reach v j → EndPin v) : ChainStop d p j c := by
  classical
  have B := M.choose_spec.1
  have T := QuietObstruction.direct hreg U (M.choose_spec.trim K) (A.le.trans V)
  have L := B.trans (K.lt.trans A.lt)
  refine ⟨{d,j,k,a},?_,?_⟩
  · intro z r
    simp only [Finset.mem_insert,Finset.mem_singleton] at r
    rcases r with rfl|rfl|rfl|rfl
    exacts [L.trans W,K.lt.trans (A.lt.trans W),A.lt.trans W,W]
  intro F s f I P R
  apply le_of_not_gt
  intro h
  have X : d ∈ F := I (by simp)
  have Y : j ∈ F := I (by simp)
  have Z : k ∈ F := I (by simp)
  have E' : a ∈ F := I (by simp)
  have D := T.map P X Y Z
  have Q : Reach (f d) (f a) := P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower L.le V) (fun _ _ => ⟨X,E'⟩)
  exact (P.mono _ Z _ E' A.lt).not_ge (N _ h R D (P.mono _ X _ Y B) Q)

include hreg in
theorem NoMovingCluster.stop (N : NoMovingCluster (o) d j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (M : AnyMotion (o) d j) (K : j ⋖ k) (A : k ⋖ a) (V : a ≤ t) (W : a < c) :
    ChainStop d d j c := by
  have B := K.le.trans (A.le.trans V)
  refine ChainStop.of_endPin hreg U M K A V W ?_
  intro v g R
  rcases (reach_le R).eq_or_lt with rfl|b
  · exact N.endPin hreg U J B M
  have X := ChainActive.before hreg (Or.inr M) R g.le
  exact (N.row hreg U J B (X.resolve_left g.ne') b
    (no_step_of_reach R b)).endPin hreg U g (b.le.trans B)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RowGuard.endPin
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainStop.of_endPin
#print axioms LogicUnity.CrossRepo.JointPinsClosure.NoMovingCluster.stop
