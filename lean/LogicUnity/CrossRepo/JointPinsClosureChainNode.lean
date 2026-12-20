import LogicUnity.CrossRepo.JointPinsClosureChainTest

/-!
# Tests at both ends of a child reach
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

/-- Data at a nonsuccessor with a last predecessor on its reach path. -/
structure ChainNode (d p j t δ l : Ω) : Prop where
  parent : ReachParent p j
  nonstep : ¬Step j
  row : RowGuard d j t δ
  lift : LiftableRoof p j
  longer : j < l
  top : IsGreatest {z | Reach j z} l
  bound : l ≤ t
  test : AnchorTest d p j l

variable (U : QuietObstruction q d t δ)
include U hreg

theorem ChainBefore.node (D : ChainBefore d p j δ)
    (A : ReachParent p j) (Yp : RowGuard d p t δ)
    (G : d ≤ p) (B : j ≤ t) (N : ¬Step j) : ∃ l, ChainNode d p j t δ l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Y := D.row hreg U A Yp G B
  have L := D.lift hreg U A Yp G B N
  have W := L.flat.recurrent_of_limit A.lt A.reach N
  have V := U.limit.1.trans_le (G.trans A.lt.le)
  have Z (z) (R : Reach j z) := U.base.top.2
    (reach_trans (Reach.lower U.base.top.1 V.le B) R)
  obtain ⟨l,R⟩ := bounded_reach_top Z
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder j
  have B' := Z _ R.1
  exact ⟨l,A,N,Y,L,H.lt.trans_le (R.2 ((next_iff H).mpr W)),R,B',
    Y.anchor_test hreg U A (fun {_ _ _ _} e v s g r => Yp e v s g (r.trans B)) G D L R B'⟩

theorem ChainNode.guard (D : ChainNode d p j t δ l) (G : d ≤ p)
    (M : AnyMotion (o) d j) : ∃ k, j ⋖ k ∧ GuardTest d j k l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder j
  have W := le_of_not_gt (H.2 D.longer)
  have V := D.row.restrict (G.trans D.parent.lt.le) (show Reach j l from D.top.1)
    (D.bound.trans_lt U.base.bound) D.bound (.inr H)
    (QuietObstruction.safe_succ hreg U M H (W.trans D.bound))
  exact ⟨_,H,V.last_test hreg U D.bound W D.top⟩

theorem ChainNode.relative (D : ChainNode d p j t δ l) (G : d ≤ p)
    (N : ¬AnyMotion (o) d j) : RelativeBlock j l l := by
  have h := G.trans_lt D.parent.lt
  exact (D.row.control hreg U h N D.top.1 D.bound).last_test hreg
    ((botElem_le hreg _).trans_lt h) D.longer.le D.top

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainBefore.node
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainNode.guard
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainNode.relative
