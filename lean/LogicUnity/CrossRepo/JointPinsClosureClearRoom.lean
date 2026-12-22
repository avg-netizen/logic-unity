import LogicUnity.CrossRepo.JointPinsClosureClearStamp

/-!
# A single bound for all maxima needed by a pin test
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

/-- Top endpoints need not vary monotonically. The first point
above p reaching v bounds every path starting in (p,v] which crosses v. -/
theorem ReachParent.room (A : ReachParent p j) (H : p < v) (X : v < j) :
    ∃ l, v ≤ l ∧ l < j ∧ ∀ a, p < a → a ≤ v → ∀ w, Reach a w → w ≤ l := by
  obtain ⟨u,g,D,T⟩ := first_reaching H
  have Y := reach_le T
  have Q (z) (R : Reach u z) : z ≤ j :=
    le_of_not_gt fun h => A.gap _ g (Y.trans_lt X) (R.lower (Y.trans X.le) h.le)
  obtain ⟨l,R⟩ := bounded_reach_top Q
  have L := R.2 T
  refine ⟨l,L,lt_of_not_ge fun h =>
    A.gap _ g (Y.trans_lt X) (Reach.lower R.1 (Y.trans X.le) h),?_⟩
  intro a r e w W
  rcases le_or_gt w v with b|b
  · exact b.trans L
  have S' := le_of_not_gt fun k => D _ r k (W.lower k.le (Y.trans b.le))
  exact R.2 (reach_trans (T.lower S' e) W)

theorem ClearFrame.interval_test (U : QuietObstruction q d t δ) (D : ClearFrame (o) d j t δ)
    (A : ReachParent p j) (M : AnyMotion (o) d b) (G : b ≤ p) (H : p < v)
    (X : v < j) (P : PinnedFrom d b v) (K : v ⋖ k)
    (V : j ≤ c) (L : j < c ∨ ¬Step j) :
    ∃ l, k ≤ l ∧ l ≤ j ∧ l < c ∧ LocalStamp b p v l := by
  obtain ⟨l,_,Y,Z⟩ := A.room H X
  have I := le_of_not_gt (K.2 X)
  have W := I.eq_or_lt.elim (fun e => e.trans_lt (L.resolve_right fun n => n ⟨_,e ▸ K⟩))
    (fun h => h.trans_le V)
  exact ⟨_,le_max_left k l,max_le I Y.le,max_lt W (Y.trans_le V),
    D.stamp hreg U M G H X P K (le_max_left _ _)
      (fun _ g h _ _ R => (Z _ g h _ R).trans (le_max_right _ _))⟩

theorem ClearFrame.whole_test (U : QuietObstruction q d t δ) (D : ClearFrame (o) d j t δ)
    (M : AnyMotion (o) d b) (P : PinnedFrom d b v)
    (T : IsGreatest {w | Reach b w} l) (B : l < j) :
    LocalStamp b b v l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
  have X := T.2 P.reach
  have Y := D.limits hreg U _ (P.lt.trans (X.trans_lt B)) M P.cofinal
  have H := Y.taller hreg U M P.pin.choose_spec P.lt T
  exact D.stamp hreg U M le_rfl P.lt (X.trans_lt B) P K (le_of_not_gt (K.2 H))
    (fun _ g h _ _ W => T.2 (reach_trans (P.reach.lower g.le h) W))

#print axioms ReachParent.room
#print axioms ClearFrame.interval_test
#print axioms ClearFrame.whole_test

end LogicUnity.CrossRepo.JointPinsClosure
