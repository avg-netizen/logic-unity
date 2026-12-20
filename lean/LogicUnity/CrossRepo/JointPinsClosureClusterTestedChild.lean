import LogicUnity.CrossRepo.JointPinsClosureClusterPinTest

/-!
# Conditional row control and a finite test at every isolated child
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

/-- Local data for a child with a parent. Agreement can fail at a
pinned child. The test at that child is still available. -/
structure TestedChild (z d p j t δ l : Ω) : Prop where
  parent : ReachParent p j
  nonstep : ¬Step j
  row : ConditionalRow z d j t δ
  lift : LiftableRoof p j
  longer : j < l
  top : IsGreatest {v | Reach j v} l
  bound : l ≤ t
  test : AnchorTest d p j l

theorem ChainNode.tested (T : ChainNode d p j t δ l) (z : Ω) :
    TestedChild z d p j t δ l :=
  ⟨T.parent,T.nonstep,T.row.conditional z,T.lift,T.longer,T.top,T.bound,T.test⟩

theorem TestedChild.ordinary (T : TestedChild (o) d p j t δ l)
    (g : d ≤ p) (N : ¬AnyMotion (o) d j) : ChainNode d p j t δ l :=
  ⟨T.parent,T.nonstep,T.row.ordinary hreg N (g.trans_lt T.parent.lt),T.lift,
    T.longer,T.top,T.bound,T.test⟩

theorem ChainBefore.tested (U : QuietObstruction q d t δ)
    (D : ChainBefore d p j δ) (A : ReachParent p j) (B : j ≤ t)
    (P : ConditionalRow (o) d p t δ) (M : ChainActive (o) d p)
    (N : IsolatedBefore (o) d j)
    (I : AnyMotion (o) d j → IsolatedCluster (o) d j) (X : ¬Step j) :
    ∃ l, TestedChild (o) d p j t δ l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases M with rfl|M
  · obtain ⟨l,W⟩ := D.node hreg U A (RowGuard.base U) le_rfl B X
    exact ⟨l,W.tested _⟩
  have g := M.choose_spec.1.le
  have Y := D.conditional hreg U A P g B
  have L := D.conditional_lift hreg U A P g B X
  have W := L.flat.recurrent_of_limit A.lt A.reach X
  have V := U.limit.1.trans_le (g.trans A.lt.le)
  have Z (z) (R : Reach j z) := U.base.top.2
    (reach_trans (Reach.lower U.base.top.1 V.le B) R)
  obtain ⟨l,R⟩ := bounded_reach_top Z
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder j
  have R' := (next_iff K).mpr W
  have b := R.2 R'
  have B' := Z _ R.1
  refine ⟨l,A,X,Y,L,K.lt.trans_le b,R,B',?_⟩
  by_cases H : ∃ u, j ⋖ u ∧ DirectPin p j u
  · obtain ⟨u,_,T⟩ := H
    have T' := T.pull (reach_refl _) A.lt K
    have E := N.ends hreg U B M A.lt
    have e := b.antisymm (E.short T A.lt K (show Reach j l from R.1))
    exact e ▸ D.pin_test hreg U A B M N (I (T.active hreg M A.lt)) X T' K R'
  push Not at H
  have Y' := D.no_pin hreg U A P g B H
  have G := P.through A.lt A.reach X B H
  exact Y'.anchor_test hreg U A G g D L R B'

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainNode.tested
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TestedChild.ordinary
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainBefore.tested
