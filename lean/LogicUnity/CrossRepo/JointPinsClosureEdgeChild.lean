import LogicUnity.CrossRepo.JointPinsClosureEdgeAgree
import LogicUnity.CrossRepo.JointPinsClosureSpineBlock

/-!
# Tests and flat roofs for children beyond a pinned input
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

theorem Pivot.le (D : Pivot z' d p j r) (H : Pivot z' d p j v) : r ≤ v := by
  rcases D.at_pin with rfl|⟨M,A,k,T,_⟩
  · exact H.low
  exact H.last _ A.lt D.high M _ T

theorem Pivot.unique (D : Pivot z' d p j r) (H : Pivot z' d p j v) : r = v :=
  (D.le H).antisymm (H.le D)

theorem GuardTail.spine (D : GuardTail d j t δ)
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d j)
    (X : SpineStop d j) (Y : SiblingPins j) : SpineRow (o) d j t δ := by
  intro n x y i e V s g v R A
  rcases D.dichotomy hreg U X e V s g v R A with B|⟨K,H⟩
  · refine Or.inl ⟨B,?_⟩
    intro m r h
    rcases h.eq_or_lt with t|t
    · exact marked_finite e B r (t.symm ▸ FiniteLayer.base _)
    exact D.before e V s g v R A r t
  have T := D.pin hreg U M H K v R
  exact Or.inr ⟨K,T.active hreg M H.1,Or.inr ⟨Y.parent T H.1,T⟩⟩

structure EdgeChild (z d p j t δ l : Ω) : Prop where
  parent : ReachParent p j
  nonstep : ¬Step j
  row : SpineRow z d j t δ
  flat : FlatRoof p j
  longer : j < l
  top : IsGreatest {v | Reach j v} l
  bound : l ≤ t
  test : (RowGuard d j t δ ∧ ∀ r, Pivot z d p j r → AnchorTest d r j l) ∨
      (AnyMotion z d p ∧ ∃ k, DirectPin p j k ∧ j ⋖ k)

variable (U : QuietObstruction q d t δ) (D : PivotBefore (botElem hreg) d p j r δ)
variable (A : ReachParent p j) (P : SpineRow (botElem hreg) d p t δ)
include U D A P hreg

theorem PivotBefore.row (G : d ≤ p) (B : j ≤ t) : SpineRow (o) d j t δ := by
  intro n x y i e V s g v R M
  rcases P e V s (A.lt.le.trans g) v (reach_trans A.reach R) M with ⟨L,Q⟩|X
  case inr =>
    have E := (X.site.resolve_left (A.lt.trans_le g).ne').1
    have Y := g.eq_or_lt.resolve_right fun h => E.gap _ A.lt h R
    exact Or.inr ⟨X.step,X.active,Or.inl Y.symm⟩
  exact Or.inl (D.agree hreg U A G B e V s g R M L Q)

theorem PivotBefore.no_pin (G : d ≤ p) (B : j ≤ t)
    (X : ¬(AnyMotion (o) d p ∧ ∃ k, DirectPin p j k ∧ j ⋖ k)) : RowGuard d j t δ := by
  intro n x y i e V s g v R M
  rcases G.eq_or_lt with rfl|G
  · obtain ⟨L,Q⟩ := RowGuard.base U e V s (A.lt.le.trans g) v (reach_trans A.reach R) M
    exact D.agree hreg U A le_rfl B e V s g R M L Q
  rcases P e V s (A.lt.le.trans g) v (reach_trans A.reach R) M with Y|Z
  · exact D.agree hreg U A G.le B e V s g R M Y.1 Y.2
  obtain ⟨E,H⟩ := Z.site.resolve_left (A.lt.trans_le g).ne'
  have Y := g.eq_or_lt.resolve_right fun h => E.gap _ A.lt h R
  have K := (ChainActive.before hreg (.inr Z.active) E.reach G.le).resolve_left G.ne'
  exact (X ⟨K,_,Y.symm ▸ H,Y.symm ▸ Z.step⟩).elim

theorem PivotBefore.child (B : j ≤ t) (G : d ≤ p) (X : ¬Step j)
    (K : ChainStop d p r j) : ∃ l, EdgeChild (o) d p j t δ l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have L := D.flat hreg U A P G B X
  have W := L.recurrent_of_limit A.lt A.reach X
  have V := U.limit.1.trans_le (G.trans A.lt.le)
  have Z (z) (R : Reach j z) := U.base.top.2
    (reach_trans (Reach.lower U.base.top.1 V.le B) R)
  obtain ⟨l,R⟩ := bounded_reach_top Z
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder j
  have b := R.2 ((next_iff H).mpr W)
  have B' := Z _ R.1
  refine ⟨l,A,X,D.row hreg U A P G B,L,H.lt.trans_le b,R,B',?_⟩
  apply or_iff_not_imp_right.mpr
  intro N
  refine ⟨D.no_pin hreg U A P G B N,?_⟩
  intro u Q
  obtain rfl := D.toPivot.unique Q
  exact D.toPivot.test hreg U (D.no_pin hreg U A P G B N) A P G D.right_before K L R B'

#print axioms GuardTail.spine
#print axioms PivotBefore.row
#print axioms PivotBefore.child

end LogicUnity.CrossRepo.JointPinsClosure
