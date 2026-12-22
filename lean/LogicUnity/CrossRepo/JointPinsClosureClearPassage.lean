import LogicUnity.CrossRepo.JointPinsClosureClearSupply

/-!
# A stage gap forces a direct pin crossing a moving reach limit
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

theorem PathBlock.clear_pass (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (D : PathBlock (o) d a t) (A : ReachParent a w) (R : Reach w t)
    (N : ClearLimits (o) d w) : PathStep (o) q d a w t δ := by
  have M : ChainActive (o) d a := D.last.lower.eq_or_lt.elim
    (fun E => Or.inl E.symm) (fun g => Or.inr (D.last.moves g))
  have B := N.window hreg U J (reach_le R) A M
  have L := B.strict hreg U J D.last.reaches
  have F : ¬AnyMotion (o) d w := fun X => A.lt.not_ge (D.last.greatest _ R X)
  obtain ⟨_,T⟩ := B.finish hreg U J (no_step_of_reach R L)
  have H := T.flat.quiet hreg A.reach (M.quiet hreg U (reach_le D.last.reaches))
  have Y := T.row.ordinary hreg F (M.low.trans_lt A.lt)
  exact ⟨D,A.lt,A.gap,Y.full hreg U J (M.low.trans_lt A.lt) F L R,H⟩

structure PinnedLimit (z d b j : Ω) : Prop where
  earlier : ClearLimits z d j
  active : AnyMotion z d j
  cofinal : ReachCofinal j j
  pin : PinnedFrom d b j

theorem first_pinned_reach_limit (N : ¬ClearLimits z' d w) :
    ∃ j b, j < w ∧ PinnedLimit z' d b j := by
  unfold ClearLimits at N
  push Not at N
  obtain ⟨v,h,M,Q,P⟩ := N
  obtain ⟨j,⟨A,H,b,Y⟩,F⟩ := (@wellFounded_lt Ω _ _).has_min
    {j | AnyMotion z' d j ∧ ReachCofinal j j ∧ IncomingPin d j} ⟨v,M,Q,P⟩
  exact ⟨j,b,(le_of_not_gt (F _ ⟨M,Q,P⟩)).trans_lt h,fun _ l a q i => F _ ⟨a,q,i⟩ l,A,H,Y⟩

theorem PinnedLimit.start (D : PinnedLimit (o) d b j) : AnyMotion (o) d b :=
  D.pin.above hreg D.active

theorem PinnedLimit.between (D : PinnedLimit (o) d b j) (H : b < v)
    (K : v < j) (R : Reach v j) : PinnedFrom d b v ∧ AnyMotion (o) d v ∧ ¬ReachCofinal v v := by
  have X := D.pin.trim hreg H R
  have V := X.active hreg (D.start hreg)
  exact ⟨X,V,fun C' => D.earlier _ K V C' ⟨_,X⟩⟩

include hreg in
theorem PinnedLimit.limit (D : PinnedLimit z' d b j) : LimitInputs b j := by
  refine ⟨D.pin.lt,?_⟩
  intro x h
  obtain ⟨v,g,k,R⟩ := D.cofinal _ (max_lt D.pin.lt h)
  have H := (le_max_left _ _).trans_lt g
  have Y := D.pin.trim hreg H R
  exact ⟨_,_,(le_max_right _ _).trans_lt g,k,H,no_step_of_reach R k,Y.pin.choose_spec⟩

theorem pinned_reach_limit_in_gap (gap : S < C) :
    ∃ q d a b j w t δ, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧ PathBlock (o) d a t ∧
      ReachParent a w ∧ Reach w t ∧ j < w ∧ PinnedLimit (o) d b j ∧
      GuardTail d b t δ ∧ LimitInputs b j := by
  obtain ⟨q,d,t,δ,h,J,U,_,P,X⟩ := first_path_in_gap hreg gap
  obtain ⟨a,w,D,A,R⟩ := PathBlock.of_quiet hreg U
  have N : ¬ClearLimits (o) d w := fun N => X ⟨_,_,D.clear_pass hreg U J A R N⟩
  obtain ⟨j,b,l,Y⟩ := first_pinned_reach_limit N
  have B := l.le.trans (reach_le R)
  have F : ClearFrame (o) d j t δ := ⟨Y.earlier,Y.earlier.nodes hreg U J B,B⟩
  exact ⟨_,_,_,_,_,_,_,_,h,J,U,P,X,D,A,R,l,Y,
    F.limits hreg U _ Y.pin.lt (Y.start hreg) Y.pin.cofinal,Y.limit hreg⟩

#print axioms PathBlock.clear_pass
#print axioms PinnedLimit.between
#print axioms PinnedLimit.limit
#print axioms pinned_reach_limit_in_gap

end LogicUnity.CrossRepo.JointPinsClosure
