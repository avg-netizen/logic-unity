import LogicUnity.CrossRepo.JointPinsClosureChainLower

/-!
# All diagram rows survive the proposed shortening of a child reach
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
theorem RowGuard.child_keep (U : QuietObstruction q d t δ) (D : RowGuard d j t δ)
    (A : ReachParent p j) (Yp : RowGuard d p j δ) (L : d ≤ p)
    (Q : LiftableRoof p j) (R : Reach j l) (w : l ≤ t)
    (P : PosCopy s' d F f) (O : o ∈ F) (E' : d ∈ F) (B : z' ∈ F) (J : j ∈ F)
    (X : f d ≤ p) (a : p ≤ z') (G : z' < j) (Z : z' ≤ f z')
    (I : ∀ z ∈ F, z < j → z ≤ z') (W : ∀ z ∈ F, z ≤ l)
    (V : ∀ z ∈ F, f z < j) (e : E n x y) (m : On F n x y) :
    E n (restoreThrough z' f ∘ x) (restoreThrough z' f ∘ y) := by
  rcases lt_or_ge (y n) j with h|h
  · have T (i) (g : i ≤ n) : y i < j := g.eq_or_lt.elim
      (fun t => (congrArg y t).trans_lt h) (fun t => (e.shape.right _ _ t le_rfl).trans h)
    exact e.congr (fun _ g => (show restoreThrough z' f _ = _ from
      if_pos (I _ (m _ g).1 ((e.shape.le _ g).trans_lt (T _ g)))).symm)
      (fun _ g => (show restoreThrough z' f _ = _ from if_pos (I _ (m _ g).2 (T _ g))).symm)
  have Y := W _ (m _ le_rfl).2
  by_cases T : ∃ i < n, j ≤ y i
  · obtain ⟨i,s,v⟩ := T
    by_cases M : Marked (Response n x y E E) (y n) d d
    · exact D.lower_marked hreg U w (L.trans A.lt.le) R G e m P B Z Y s v M
    have c := (Y.trans w).trans_lt U.base.bound
    have H := QuietObstruction.exceptional hreg U e c s (L.trans (A.lt.le.trans v))
      ((e.shape.right _ _ s le_rfl).le.trans (Y.trans w)) M
    exact Yp.lower_exception hreg U A ((reach_le R).trans w) L a e m P O E' B Z X
      (V _ (m _ le_rfl).2).le s (G.trans_le v) H
  push Not at T
  exact lower_unpinned e m P B J a G Z Q A.reach (R.lower h Y) h (V _ (m _ le_rfl).2) I T

theorem no_anchor (N : ¬AnchorTest d p j l) (W : ∀ z ∈ F, z ≤ l) :
    ∃ s f, PosCopy s d F f ∧ f d ≤ p ∧ p ≤ f p ∧ f j < j := by
  by_contra! H
  refine N ⟨F,W,?_⟩
  intro G _ f I P X Y
  exact H _ _ (P.restrict I) X Y

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RowGuard.child_keep
#print axioms LogicUnity.CrossRepo.JointPinsClosure.no_anchor
