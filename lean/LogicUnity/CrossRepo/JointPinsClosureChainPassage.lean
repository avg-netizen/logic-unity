import LogicUnity.CrossRepo.JointPinsClosureChainAdvance

/-!
# Every failed passage forces accumulation of moving starts on one reach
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

theorem PathBlock.of_quiet (U : QuietObstruction q d t δ) :
    ∃ a w, PathBlock (o) d a t ∧ ReachParent a w ∧ Reach w t := by
  have R := (U.limit.reach hreg U.lt.le).2
  obtain ⟨a,A⟩ := moving_maximum hreg ((botElem_le hreg _).trans_lt U.limit.1) R
  have D : PathBlock (o) d a t := ⟨(U.limit.rigid hreg U.lt U.base.bound).path,R,A⟩
  have G := (reach_le A.reaches).lt_of_ne fun h => by
    obtain ⟨_,K⟩ := A.moves (U.lt.trans_eq h.symm)
    exact U.no_top hreg (h ▸ K)
  obtain ⟨w,g,W,_,K⟩ := D.next hreg G
  exact ⟨_,_,D,⟨g,A.reaches.lower g.le (reach_le W),K⟩,W⟩

theorem PathBlock.pass (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (D : PathBlock (o) d a t) (A : ReachParent a w) (R : Reach w t)
    (N : NoMovingCluster (o) d w) : PathStep (o) q d a w t δ := by
  have M : ChainActive (o) d a := D.last.lower.eq_or_lt.elim
    (fun E => Or.inl E.symm) (fun g => Or.inr (D.last.moves g))
  have B := N.window hreg U J (reach_le R) A M
  have L := B.strict hreg U J D.last.reaches
  obtain ⟨_,T⟩ := B.finish hreg U J (no_step_of_reach R L)
  have H := T.lift.quiet hreg A.reach (M.quiet hreg U (reach_le D.last.reaches))
  have F : ¬AnyMotion (o) d w := fun X => A.lt.not_ge (D.last.greatest _ R X)
  exact ⟨D,A.lt,A.gap,T.row.full hreg U J (M.low.trans_lt A.lt) F L R,H⟩

theorem QuietObstruction.passage (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (N : NoMovingCluster (o) d t) :
    PathSuccess (o) q d t δ := by
  obtain ⟨a,w,D,A,R⟩ := PathBlock.of_quiet hreg U
  exact ⟨a,w,D.pass hreg U J A R (fun _ h => N _ (h.trans_le (reach_le R)))⟩

/-- At a first failed passage the earlier starts need not have bounded
finite length. A moving input with cofinal reach predecessors is necessary. -/
theorem moving_cluster_in_gap (gap : S < C) :
    ∃ q d a j w t δ, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      PathBlock (o) d a t ∧ ReachParent a w ∧ Reach w t ∧ j < w ∧
      NoMovingCluster (o) d j ∧ AnyMotion (o) d j ∧ ReachCofinal j j := by
  obtain ⟨q,d,t,δ,h,J,U,_,P,X⟩ := first_path_in_gap hreg gap
  obtain ⟨a,w,D,A,R⟩ := PathBlock.of_quiet hreg U
  have N : ¬NoMovingCluster (o) d w := fun N => X ⟨_,_,D.pass hreg U J A R N⟩
  unfold NoMovingCluster at N
  push Not at N
  obtain ⟨v,b,M,Q⟩ := N
  obtain ⟨j,⟨H,L⟩,T⟩ := (@wellFounded_lt Ω _ _).has_min
    {j | AnyMotion (o) d j ∧ ReachCofinal j j} ⟨v,M,Q⟩
  exact ⟨_,_,_,_,_,_,_,h,J,U,P,X,D,A,R,(le_of_not_gt (T _ ⟨M,Q⟩)).trans_lt b,
    fun _ k Y Z => T _ ⟨Y,Z⟩ k,H,L⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathBlock.pass
#print axioms LogicUnity.CrossRepo.JointPinsClosure.QuietObstruction.passage
#print axioms LogicUnity.CrossRepo.JointPinsClosure.moving_cluster_in_gap
