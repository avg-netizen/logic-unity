import LogicUnity.CrossRepo.JointPinsClosureSourcePassage

/-!
# An actual pin at the first accumulation of strict inputs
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

theorem first_input_limit (N : ¬PinInitial z' d w) :
    ∃ j b, j < w ∧ PinInitial z' d j ∧ AnyMotion z' d b ∧ InputLimit b j := by
  unfold PinInitial at N
  push Not at N
  obtain ⟨p,_,P,c,h,L⟩ := N
  obtain ⟨v,g,V⟩ := input_limit_of_no_last L
  obtain ⟨j,⟨b,H,Y⟩,M⟩ := (@wellFounded_lt Ω _ _).has_min
    {j | ∃ b, AnyMotion z' d b ∧ InputLimit b j} ⟨v,p,P,V⟩
  refine ⟨j,b,(le_of_not_gt (M _ ⟨p,P,V⟩)).trans_lt (g.trans_lt h),?_,H,Y⟩
  intro a _ X r l
  by_contra Q
  obtain ⟨u,k,U⟩ := input_limit_of_no_last Q
  exact M _ ⟨a,X,U⟩ (k.trans_lt l)

theorem InputLimit.pull (T : InputLimit b j) (H : b < v) (B : v < j)
    (R : Reach v j) (K : v ⋖ k) : DirectPin b v k := by
  obtain ⟨_,_,g,l,_,P⟩ := T.near _ B
  exact P.pull (R.lower g.le l.le) H K

theorem InputLimit.predecessor (T : InputLimit b j) (M : AnyMotion (o) d b)
    (H : b ≤ v) (B : v < j) (R : Reach v j) : AnyMotion (o) d v := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases H.eq_or_lt with rfl|h
  · exact M
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
  exact (T.pull h B R K).active hreg M h

theorem InputLimit.quiet (T : InputLimit b j) (M : AnyMotion (o) d b)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (I : PinInitial (o) d j) (B : j ≤ t) : QuietRoof q j := by
  by_cases Q : ReachCofinal j j
  · intro n x y e V i s g
    refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun h => ?_
    obtain ⟨a,r,k,R⟩ := Q _ (max_lt T.lt ((e.shape.right _ _ s le_rfl).trans_eq V))
    have P := T.predecessor hreg M ((le_max_left _ _).trans r.le) k R
    have X := U.quiet_at hreg P.choose_spec (k.le.trans B)
    have Y := descend hreg e (show Reach a (y n) from V.symm ▸ R) s
      ((le_max_right _ _).trans_lt r) h
    exact h.ne (X _ _ _ Y.2 rfl 1 (by decide) g)
  obtain ⟨a,r,A⟩ := reach_parent_of_gap hreg T.reach T.lt Q
  have P := T.predecessor hreg M r A.lt A.reach
  have D := I.source_window hreg U J B A (.inr P)
  obtain ⟨_,Y⟩ := D.finish hreg U J T.no_step
  exact Y.flat.quiet hreg A.reach (U.quiet_at hreg P.choose_spec (A.lt.le.trans B))

theorem InputLimit.first_pin (T : InputLimit b j) (M : AnyMotion (o) d b)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (I : PinInitial (o) d j) (B : j ≤ t) (K : j ⋖ k) : DirectPin b j k := by
  have L := U.limit.flat B U.base.bound (T.quiet hreg M U J I B)
  exact T.pin (fun _ _ _ e X Y _ i g => L _ _ _ e X Y _ i (M.choose_spec.1.le.trans g)) K

theorem first_pinned_limit_in_gap (gap : S < C) :
    ∃ q d a b j k w t δ, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      PathBlock (o) d a t ∧ ReachParent a w ∧ Reach w t ∧ j < w ∧
      PinInitial (o) d j ∧ AnyMotion (o) d b ∧ InputLimit b j ∧
      j ⋖ k ∧ DirectPin b j k ∧ AnyMotion (o) d j ∧ QuietRoof q j := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q,d,t,δ,h,J,U,_,P,X⟩ := first_path_in_gap hreg gap
  obtain ⟨a,w,D,A,R⟩ := PathBlock.of_quiet hreg U
  have N : ¬PinInitial (o) d w := fun N => X ⟨_,_,D.initial_pass hreg U J A R N⟩
  obtain ⟨j,b,l,I,M,T⟩ := first_input_limit N
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder j
  have B := l.le.trans (reach_le R)
  have Y := T.first_pin hreg M U J I B K
  exact ⟨_,_,_,_,_,_,_,_,_,h,J,U,P,X,D,A,R,l,I,M,T,K,Y,Y.active hreg M T.lt,
    T.quiet hreg M U J I B⟩

#print axioms InputLimit.quiet
#print axioms InputLimit.first_pin
#print axioms first_pinned_limit_in_gap

end LogicUnity.CrossRepo.JointPinsClosure
