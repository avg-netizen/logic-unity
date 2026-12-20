import LogicUnity.CrossRepo.JointPinsClosureClusterCross

/-!
# Restoring through a guarded start using the row condition at the image of d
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
variable (U : QuietObstruction q d t δ) (D : RootGuard (botElem hreg) d j k l)
include U D

theorem RootGuard.keep_inside (B : l ≤ t)
    (e : E n x y) (m : On F n x y) (P : PosCopy s' d F f)
    (O : o ∈ F) (A : d ∈ F) (J : j ∈ F) (K : k ∈ F) (X : j ≤ f j)
    (L : RowGuard d (f d) l δ) (T : y n ≤ l) (V : f (y n) ≤ l) (W : y n < c)
    (I : RootFixBelow d j k c) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  rcases le_or_gt (y n) k with h|h
  · have Y (i) (g : i ≤ n) : y i ≤ k := g.eq_or_lt.elim
      (fun z => (congrArg y z).le.trans h) (fun z => (e.shape.right _ _ z le_rfl).le.trans h)
    exact e.congr (fun _ g => (show restoreThrough k f _ = _ from
      if_pos ((e.shape.le _ g).trans (Y _ g))).symm)
      (fun _ g => (show restoreThrough k f _ = _ from if_pos (Y _ g)).symm)
  have R := D.raise P.mono J K X
  by_cases Z : ∃ i < n, j ≤ y i
  · obtain ⟨i,p,z⟩ := Z
    by_cases M : Marked (Response n x y E E) (y n) d d
    · exact keep_root_pin hreg e m P K R h (D.row e h T p z M).2 (I e h W p z M)
    have N := QuietObstruction.exceptional hreg U e ((T.trans B).trans_lt U.base.bound)
      p (D.low.trans z) ((e.shape.right _ _ p le_rfl).le.trans (T.trans B)) M
    exact D.keep_cross hreg U B e m P O A K R L V p h (T.trans B) N
  push Not at Z
  have H := R.trans_lt (P.mono _ K _ (m _ le_rfl).2 h)
  exact restore_lower D.finite e m h Z (D.reach.lower (D.finite.le.trans h.le) T)
    (D.reach.lower (D.finite.le.trans H.le) V) H (restore_order P.mono K R)
    (P.keep _ _ _ e m) K R P.mono

theorem RootGuard.reset (B : l ≤ t) (P : PosCopy s' d F f)
    (O : o ∈ F) (A : d ∈ F) (J : j ∈ F) (K : k ∈ F) (X : j ≤ f j)
    (L : RowGuard d (f d) l δ) (T : ∀ z ∈ F, z ≤ l) (V : ∀ z ∈ F, f z ≤ l) :
    PosCopy s' k F (restoreThrough k f) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨c,H⟩ := exists_covBy_of_noMaxOrder l
  have R := D.raise P.mono J K X
  refine ⟨restore_order P.mono K R,fun _ _ g => if_pos g.le,?_,?_⟩
  · intro z m
    rcases le_or_gt z k with g|g
    · exact (show restoreThrough k f z = z from if_pos g).trans_lt
        (g.trans_lt (R.trans_lt (P.bound _ K)))
    exact (show restoreThrough k f z = f z from if_neg g.not_ge).trans_lt (P.bound _ m)
  intro n x y e m
  have a := (m _ le_rfl).2
  exact D.keep_inside hreg U B e m P O A J K X L (T _ a) (V _ a) ((T _ a).trans_lt H.lt)
    (D.fix_below hreg U B c (fun _ g => H.le_of_lt g))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootGuard.keep_inside
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootGuard.reset
