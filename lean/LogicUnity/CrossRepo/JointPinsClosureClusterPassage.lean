import LogicUnity.CrossRepo.JointPinsClosureClusterInduction

/-!
# A strict E gap requires a second accumulation of moving starts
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

theorem PathBlock.isolated_pass (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (D : PathBlock (o) d a t) (A : ReachParent a w) (R : Reach w t)
    (N : IsolatedBefore (o) d w) : PathStep (o) q d a w t δ := by
  have M : ChainActive (o) d a := D.last.lower.eq_or_lt.elim
    (fun E => Or.inl E.symm) (fun g => Or.inr (D.last.moves g))
  have B := N.window hreg U J (reach_le R) A M
  have L := B.strict hreg U J D.last.reaches
  have F : ¬AnyMotion (o) d w := fun X => A.lt.not_ge (D.last.greatest _ R X)
  obtain ⟨_,T⟩ := B.finish hreg U J (no_step_of_reach R L) (fun H => (F H).elim)
  have H := T.lift.quiet hreg A.reach (M.quiet hreg U (reach_le D.last.reaches))
  have T := T.ordinary hreg M.low F
  exact ⟨D,A.lt,A.gap,T.row.full hreg U J (M.low.trans_lt A.lt) F L R,H⟩

theorem QuietObstruction.isolated_passage (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (N : IsolatedBefore (o) d t) :
    PathSuccess (o) q d t δ := by
  obtain ⟨a,w,D,A,R⟩ := PathBlock.of_quiet hreg U
  exact ⟨a,w,D.isolated_pass hreg U J A R (fun _ h => N _ (h.trans_le (reach_le R)))⟩

/-- A moving point approached by moving inputs, each in turn approached
by moving inputs that reach it. The intermediate points need not reach j. -/
def RepeatedCluster (z d j : Ω) :=
  AnyMotion z d j ∧ ∀ r < j, ∃ v, r < v ∧ v < j ∧ AnyMotion z d v ∧ ReachCofinal v v

theorem repeated_cluster_in_gap (gap : S < C) :
    ∃ q d a j w t δ, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      PathBlock (o) d a t ∧ ReachParent a w ∧ Reach w t ∧ j < w ∧
      IsolatedBefore (o) d j ∧ RepeatedCluster (o) d j := by
  obtain ⟨q,d,t,δ,h,J,U,_,P,X⟩ := first_path_in_gap hreg gap
  obtain ⟨a,w,D,A,R⟩ := PathBlock.of_quiet hreg U
  have N : ¬IsolatedBefore (o) d w := fun N => X ⟨_,_,D.isolated_pass hreg U J A R N⟩
  unfold IsolatedBefore IsolatedCluster at N
  push Not at N
  obtain ⟨v,b,M,Q⟩ := N
  obtain ⟨j,H,T⟩ := (@wellFounded_lt Ω _ _).has_min
    {j | RepeatedCluster (o) d j} ⟨v,M,Q⟩
  refine ⟨_,_,_,_,_,_,_,h,J,U,P,X,D,A,R,(le_of_not_gt (T _ ⟨M,Q⟩)).trans_lt b,?_,H⟩
  intro z k Y
  by_contra Z
  unfold IsolatedCluster at Z
  push Not at Z
  exact T _ ⟨Y,Z⟩ k

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathBlock.isolated_pass
#print axioms LogicUnity.CrossRepo.JointPinsClosure.QuietObstruction.isolated_passage
#print axioms LogicUnity.CrossRepo.JointPinsClosure.repeated_cluster_in_gap
