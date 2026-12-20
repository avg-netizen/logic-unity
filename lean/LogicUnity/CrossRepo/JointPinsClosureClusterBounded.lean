import LogicUnity.CrossRepo.JointPinsClosureClusterChild
import LogicUnity.CrossRepo.JointPinsClosureClusterDisplacement

/-!
# Bounding the reaches of earlier moving accumulations below a child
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

/-- If clusters stay below r, their reaches below a free child j
are bounded away from j as well. -/
theorem ReachParent.bounded_clusters (D : ReachParent p j)
    (I : IsolatedCluster z' d j) :
    ∃ b, p ≤ b ∧ b < j ∧ ∀ a, p < a → a < j → AnyMotion z' d a →
      ReachCofinal a a → ∀ w, a ≤ w → Reach a w → w ≤ b := by
  classical
  obtain ⟨r,h,N⟩ := I
  let x := max p r
  have X := max_lt D.lt h
  have G : p ≤ x := le_max_left _ _
  by_cases Y : ∃ a, p < a ∧ Reach a x
  · obtain ⟨a,⟨k,R⟩,E⟩ := (@wellFounded_lt Ω _ _).has_min
      {a | p < a ∧ Reach a x} Y
    have L := (reach_le R).trans_lt X
    have W (v) (M : Reach a v) := lt_of_not_ge fun u => D.gap _ k L (M.lower L.le u)
    obtain ⟨l,B⟩ := bounded_reach_top (fun _ M => (W _ M).le)
    refine ⟨l,G.trans (B.2 R),W _ B.1,?_⟩
    intro b g z M Q w _ P
    have H : b ≤ x := (le_of_not_gt fun e => N b e z M Q).trans (le_max_right _ _)
    rcases le_or_gt w x with v|v
    · exact v.trans (B.2 R)
    have A := le_of_not_gt (E b ⟨g,P.lower H v.le⟩)
    exact B.2 (reach_trans (R.lower A H) P)
  refine ⟨x,G,X,?_⟩
  intro a g z M Q w _ P
  have H : a ≤ x := (le_of_not_gt fun e => N a e z M Q).trans (le_max_right _ _)
  exact le_of_not_gt fun v => Y ⟨_,g,P.lower H v.le⟩

theorem ChainBefore.high_anchor (D : ChainBefore d p j δ)
    (A : ReachParent p j) (I : IsolatedCluster z' d j) :
    ∃ b, p ≤ b ∧ b < j ∧ AnchoredBefore d p b j ∧ ∀ a, p < a → a < j →
      AnyMotion z' d a → ReachCofinal a a → ∀ w, Reach a w → w ≤ b := by
  obtain ⟨_,g,h,B⟩ := A.bounded_clusters I
  obtain ⟨b,k,u,T,_⟩ := D.cover _ g h
  exact ⟨_,g.trans k,u,T,fun _ l v m q _ r => (B _ l v m q _ (reach_le r) r).trans k⟩

include hreg in
theorem ChainActive.image_above (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d p) (H : p ⋖ u)
    (P : PosCopy s' d F f) (O : o ∈ F) (X : d ∈ F) (Y : p ∈ F) (Z : u ∈ F)
    (L : f d ≤ d) (g : p ≤ f p) (W : f u ≤ t) : AnyMotion (o) d (f p) := by
  have T := (M.choose_spec.trim H).map P O X Y Z
  rw [P.fix _ O M.choose_spec.lo] at T
  have V := W.trans_lt U.base.bound
  have A := M.choose_spec.1.trans_le g
  have B := T.hi.le.trans W
  have R := (U.limit.reach hreg U.lt.le).2.lower A.le B
  have D := RowGuard.base U T.2 V (i:=1) (by decide) A.le B R
  exact ⟨_,(QuietObstruction.exceptional hreg U T.2 V (i:=1) (by decide)
    A.le B (fun Q => T.1.ne ((D Q).2 1 (by decide) L))).motion⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ReachParent.bounded_clusters
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainBefore.high_anchor
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainActive.image_above
