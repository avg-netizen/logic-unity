import LogicUnity.CrossRepo.JointPinsClosureClusterStop

/-!
# Tests for images of a point above a prescribed threshold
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

/-- A finite test below c that keeps the image of w at least j. -/
def ClusterBound (d p j w c : Ω) :=
  ∃ A : Finset Ω, (∀ z ∈ A, z < c) ∧ ∀ ⦃F s f⦄, A ⊆ F → PosCopy s d F f →
    f d ≤ p → p ≤ f p → j ≤ f w

theorem ClusterBound.anchor (T : ClusterBound d p j j c) (H : j < c) : AnchoredBefore d p j c := by
  classical
  obtain ⟨A,B,T⟩ := T
  let G := insert j A
  have m : G.Nonempty := Finset.insert_nonempty _ _
  have L : G.max' m < c :=
    (Finset.mem_insert.mp (G.max'_mem m)).elim (fun e => e.trans_lt H) (B _)
  exact ⟨_,L,A,fun _ i => G.le_max' _ (Finset.mem_insert_of_mem i),T⟩

theorem no_clusterBound (N : ¬ClusterBound d p j w c) (L : ∀ z ∈ F, z < c) :
    ∃ s f, PosCopy s d F f ∧ f d ≤ p ∧ p ≤ f p ∧ f w < j := by
  by_contra! H
  refine N ⟨F,L,?_⟩
  intro G _ f I P X Y
  exact H _ _ (P.restrict I) X Y

structure ClusterTests (d p j c : Ω) : Prop where
  base : d ≤ p
  smaller : p < j
  path : Reach p j
  room : ∀ w, Reach j w → w < c
  earlier : ∀ b, p < b → b < j → Reach b j → AnchoredBefore d p b c

theorem ClusterTests.low (D : ClusterTests d p j c)
    (R : Reach j w) : w < c := D.room _ R

variable (U : QuietObstruction q d t δ) (D : RootGuard (botElem hreg) d j k l)
include U D hreg

theorem RootGuard.reset_le (B : l ≤ t) (P : PosCopy s' d F f)
    (O : o ∈ F) (A : d ∈ F) (J : j ∈ F) (K : k ∈ F) (X : j ≤ f j)
    (L : f d ≤ k) (T : ∀ z ∈ F, z ≤ l) (V : ∀ z ∈ F, f z ≤ l) :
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
  exact D.keep hreg U B e m P O A J K X L (T _ a) (V _ a) ((T _ a).trans_lt H.lt)
    (D.fix_below hreg U B c (fun _ g => H.le_of_lt g))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ClusterBound.anchor
#print axioms LogicUnity.CrossRepo.JointPinsClosure.no_clusterBound
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ClusterTests.low
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootGuard.reset_le
