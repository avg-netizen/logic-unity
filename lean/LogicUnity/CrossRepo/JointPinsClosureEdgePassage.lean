import LogicUnity.CrossRepo.JointPinsClosureEdgeInduction

/-!
# A later moving accumulation is necessary for a gap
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

theorem PathBlock.sibling_pass (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (D : PathBlock (o) d a t) (A : ReachParent a w) (R : Reach w t)
    (N : EarlierSiblings (o) d w) : PathStep (o) q d a w t δ := by
  have M : ChainActive (o) d a := D.last.lower.eq_or_lt.elim
    (fun E => Or.inl E.symm) (fun g => Or.inr (D.last.moves g))
  have B := EarlierSiblings.edge_window hreg N U J (reach_le R) A M
  have L := B.strict hreg U J D.last.reaches
  have F : ¬AnyMotion (o) d w := fun X => A.lt.not_ge (D.last.greatest _ R X)
  obtain ⟨_,T⟩ := B.finish hreg U J (no_step_of_reach R L)
  have H := T.flat.quiet hreg A.reach (M.quiet hreg U (reach_le D.last.reaches))
  have Y := T.row.ordinary hreg F (M.low.trans_lt A.lt)
  exact ⟨D,A.lt,A.gap,Y.full hreg U J (M.low.trans_lt A.lt) F L R,H⟩

theorem PathBlock.edge_pass (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (D : PathBlock (o) d a t) (A : ReachParent a w) (R : Reach w t)
    (N : EarlierClear (o) d w) : PathStep (o) q d a w t δ := by
  exact D.sibling_pass hreg U J A R ((N.singles hreg).siblings hreg)

theorem QuietObstruction.edge_passage (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (N : EarlierClear (o) d t) :
    PathSuccess (o) q d t δ := by
  obtain ⟨a,w,D,A,R⟩ := PathBlock.of_quiet hreg U
  exact ⟨a,w,D.edge_pass hreg U J A R (fun _ h => N _ (h.trans_le (reach_le R)))⟩

/-- A gap requires an active start reaching another moving accumulation
strictly past a pinned input. -/
theorem moving_limit_after_pin_in_gap (gap : S < C) :
    ∃ q d a j w t δ, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      PathBlock (o) d a t ∧ ReachParent a w ∧ Reach w t ∧ j < w ∧
      EarlierClear (o) d j ∧ AnyMotion (o) d j ∧ ¬ClearPin (o) d j := by
  obtain ⟨q,d,t,δ,h,J,U,_,P,X⟩ := first_path_in_gap hreg gap
  obtain ⟨a,w,D,A,R⟩ := PathBlock.of_quiet hreg U
  have N : ¬EarlierClear (o) d w := fun N => X ⟨_,_,D.edge_pass hreg U J A R N⟩
  unfold EarlierClear at N
  push Not at N
  obtain ⟨v,b,M,Q⟩ := N
  obtain ⟨j,H,T⟩ := (@wellFounded_lt Ω _ _).has_min
    {j | AnyMotion (o) d j ∧ ¬ClearPin (o) d j} ⟨v,M,Q⟩
  refine ⟨_,_,_,_,_,_,_,h,J,U,P,X,D,A,R,(le_of_not_gt (T _ ⟨M,Q⟩)).trans_lt b,?_,H⟩
  exact fun z k Y => of_not_not fun Z => T _ ⟨Y,Z⟩ k

/-- A strict gap requires a strict pin with an intermediate
reach predecessor or a cut with pins cofinal from below. -/
theorem non_sibling_in_gap (gap : S < C) :
    ∃ q d a j w t δ, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      PathBlock (o) d a t ∧ ReachParent a w ∧ Reach w t ∧ j < w ∧
      EarlierSiblings (o) d j ∧ AnyMotion (o) d j ∧ ¬SiblingPins j := by
  obtain ⟨q,d,t,δ,h,J,U,_,P,X⟩ := first_path_in_gap hreg gap
  obtain ⟨a,w,D,A,R⟩ := PathBlock.of_quiet hreg U
  have N : ¬EarlierSiblings (o) d w := fun N => X ⟨_,_,D.sibling_pass hreg U J A R N⟩
  unfold EarlierSiblings at N
  push Not at N
  obtain ⟨v,b,M,Q⟩ := N
  obtain ⟨j,H,T⟩ := (@wellFounded_lt Ω _ _).has_min
    {j | AnyMotion (o) d j ∧ ¬SiblingPins j} ⟨v,M,Q⟩
  refine ⟨_,_,_,_,_,_,_,h,J,U,P,X,D,A,R,(le_of_not_gt (T _ ⟨M,Q⟩)).trans_lt b,?_,H⟩
  exact fun z k Y => of_not_not fun Z => T _ ⟨Y,Z⟩ k

#print axioms PathBlock.sibling_pass
#print axioms non_sibling_in_gap
#print axioms PathBlock.edge_pass
#print axioms QuietObstruction.edge_passage
#print axioms moving_limit_after_pin_in_gap

end LogicUnity.CrossRepo.JointPinsClosure
