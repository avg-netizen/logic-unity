import LogicUnity.CrossRepo.JointPinsClosurePinShortRows

/-!
# The immediate child with successor points above a pin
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
open JointPinsClosureClusterSite (EarlierEnds)

section
variable (U : QuietObstruction q d t δ) (D : ChainBefore d p j δ)
variable (A : ReachParent p j) (Yp : ShortRow (botElem hreg) d p t δ)
include U D A Yp hreg

theorem ChainBefore.short_row (G : d ≤ p) (B : j ≤ t) : ShortRow (o) d j t δ := by
  intro n x y i e V s g v R M
  rcases Yp e V s (A.lt.le.trans g) v (reach_trans A.reach R) M with ⟨L,Q⟩|X
  case inr =>
    have E := (X.site.resolve_left (A.lt.trans_le g).ne').1
    have Y := g.eq_or_lt.resolve_right fun h => E.gap _ A.lt h R
    exact Or.inr ⟨X.step,X.active,fun _ Z => X.cap _ (reach_trans A.reach Z),Or.inl Y.symm⟩
  exact Or.inl (D.agree_child hreg U A G B e V s g R M L Q)

theorem ChainBefore.short_lift (G : d ≤ p) (B : j ≤ t) (N : ¬Step j) : LiftableRoof p j := by
  refine ⟨A.lt,?_,A.gap⟩
  intro n x y e H i s g
  have V := H.trans_lt (B.trans_lt U.base.bound)
  have h := ((e.shape.right _ _ s le_rfl).trans_eq H).le
  have v := h.trans B
  have M : Marked (Response n x y E E) (y n) d d := by
    by_contra W
    have X := QuietObstruction.exceptional hreg U e V s (G.trans g) v W
    exact N ⟨_,H ▸ U.immediate hreg X.motion⟩
  obtain ⟨L,Q⟩ := (Yp e V s g v (A.reach.lower g h) M).resolve_right
    fun X => N ⟨_,H ▸ X.step⟩
  have X := le_of_not_gt fun r => r.not_ge (g.trans_eq (Q _ s.le r.le).symm)
  intro m r
  rcases r.eq_or_lt with rfl|r
  · exact D.terminal hreg U e V H N s G X B M L
  rcases le_or_gt (x m) p with z|z
  · exact Q _ r.le z
  exact D.fixed hreg U e V H.ge (.inr N) r G z.le
    (((e.shape.le _ r.le).trans_lt (e.shape.right _ _ r le_rfl)).trans_eq H) B M L

theorem ChainBefore.short_no_pin (G : d ≤ p) (B : j ≤ t)
    (X : ∀ k, j ⋖ k → ¬DirectPin p j k) : RowGuard d j t δ := by
  intro n x y i e V s g v R M
  rcases Yp e V s (A.lt.le.trans g) v (reach_trans A.reach R) M with Y|Z
  · exact D.agree_child hreg U A G B e V s g R M Y.1 Y.2
  obtain ⟨E,H⟩ := Z.site.resolve_left (A.lt.trans_le g).ne'
  have Y := g.eq_or_lt.resolve_right fun h => E.gap _ A.lt h R
  exact (X _ (Y.symm ▸ Z.step) (Y.symm ▸ H)).elim

end

theorem GuardLimit.short (D : GuardLimit d j t δ)
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d j)
    (X : ShortPin j) (Y : SinglePin j) : ShortRow (o) d j t δ := by
  intro n x y i e V s g v R A
  rcases D.dichotomy hreg U e V s g v R A with B|⟨K,H⟩
  · refine Or.inl ⟨B,?_⟩
    intro m r h
    rcases h.eq_or_lt with t|t
    · exact marked_finite e B r (t.symm ▸ FiniteLayer.base _)
    exact D.before e V s g v R A r t
  have T := D.pin hreg U M H K v R
  exact Or.inr ⟨K,T.active hreg M H.1,fun _ l => X T H.1 l,
    Or.inr ⟨Y.parent hreg T H.1,T⟩⟩

/-- At a directly pinned child, keep the pin data for use with the
outer tests. Other children have a test relative to their own parent. -/
structure ShortChild (z d p j t δ l : Ω) : Prop where
  parent : ReachParent p j
  nonstep : ¬Step j
  row : ShortRow z d j t δ
  lift : LiftableRoof p j
  longer : j < l
  top : IsGreatest {v | Reach j v} l
  bound : l ≤ t
  test : AnchorTest d p j l ∨ (AnyMotion z d p ∧ ∃ k, DirectPin p j k ∧ j ⋖ k)

theorem ChainNode.short_child (T : ChainNode d p j t δ l) (z : Ω) :
    ShortChild z d p j t δ l :=
  ⟨T.parent,T.nonstep,T.row.short_row z,T.lift,T.longer,T.top,T.bound,.inl T.test⟩

theorem ShortChild.ordinary (T : ShortChild (o) d p j t δ l)
    (g : d ≤ p) (N : ¬AnyMotion (o) d j) : ChainNode d p j t δ l :=
  ⟨T.parent,T.nonstep,T.row.ordinary hreg N (g.trans_lt T.parent.lt),T.lift,
    T.longer,T.top,T.bound,T.test.resolve_right
      (fun ⟨M,_,P,_⟩ => N (P.active hreg M T.parent.lt))⟩

theorem ChainBefore.short_child (U : QuietObstruction q d t δ)
    (D : ChainBefore d p j δ) (A : ReachParent p j) (B : j ≤ t)
    (P : ShortRow (o) d p t δ) (M : ChainActive (o) d p)
    (X : ¬Step j) :
    ∃ l, ShortChild (o) d p j t δ l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases M with rfl|M
  · obtain ⟨l,W⟩ := D.node hreg U A (RowGuard.base U) le_rfl B X
    exact ⟨l,W.short_child _⟩
  have g := M.choose_spec.1.le
  have Y := D.short_row hreg U A P g B
  have L := D.short_lift hreg U A P g B X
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
    exact Or.inr ⟨M,_,T',K⟩
  push Not at H
  have Y' := D.short_no_pin hreg U A P g B H
  have G := P.through A.lt A.reach X B H
  exact Or.inl (Y'.anchor_test hreg U A G g D L R B')

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.short
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShortChild.ordinary
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainBefore.short_child
