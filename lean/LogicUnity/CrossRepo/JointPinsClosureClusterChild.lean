import LogicUnity.CrossRepo.JointPinsClosureClusterEarlier

/-!
# Passing the conditional row test to an immediate reach child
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
variable (U : QuietObstruction q d t δ) (D : ChainBefore d p j δ)
variable (A : ReachParent p j) (Yp : ConditionalRow (botElem hreg) d p t δ)
include U D A Yp hreg

omit Yp in
theorem ChainBefore.agree_child (G : d ≤ p) (B : j ≤ t) (e : E n x y)
    (V : y n < δ) (s : i < n) (g : j ≤ y i) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (L : Marked (Response n x y E E) (y n) p p) (Q : ∀ m ≤ n, x m ≤ p → x m = y m) :
    Marked (Response n x y E E) (y n) j j ∧ ∀ m ≤ n, x m ≤ j → x m = y m := by
  have b := g.trans_lt (e.shape.right _ _ s le_rfl)
  have K (m) (r : m < n) (w : x m < j) : x m = y m :=
    (le_or_gt (x m) p).elim (Q _ r.le)
      (fun l => D.fixed hreg U e V b.le (.inl b) r G l.le w B M L)
  have J := le_of_not_gt fun h => h.not_ge (g.trans_eq (K _ s h).symm)
  have T := A.mark e s J R L
  refine ⟨T,?_⟩
  intro m r a
  rcases a.eq_or_lt with t|t
  · exact marked_finite e T r (t.symm ▸ FiniteLayer.base _)
  exact K _ (r.lt_of_ne fun h => (J.trans_lt (e.shape.left _ _ s le_rfl)).not_ge
    ((congrArg x h).ge.trans a)) t

theorem ChainBefore.conditional (G : d ≤ p) (B : j ≤ t) : ConditionalRow (o) d j t δ := by
  intro n x y i e V s g v R M
  rcases Yp e V s (A.lt.le.trans g) v (reach_trans A.reach R) M with ⟨L,Q⟩|X
  case inr =>
    have E := (X.site.resolve_left (A.lt.trans_le g).ne').1
    have Y := g.eq_or_lt.resolve_right fun h => E.gap _ A.lt h R
    exact Or.inr ⟨X.step,X.active,fun _ Z => X.cap _ (reach_trans A.reach Z),Or.inl Y.symm⟩
  exact Or.inl (D.agree_child hreg U A G B e V s g R M L Q)

theorem ChainBefore.conditional_lift (G : d ≤ p) (B : j ≤ t) (N : ¬Step j) : LiftableRoof p j := by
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

theorem ChainBefore.no_pin (G : d ≤ p) (B : j ≤ t)
    (X : ∀ k, j ⋖ k → ¬DirectPin p j k) : RowGuard d j t δ := by
  intro n x y i e V s g v R M
  rcases Yp e V s (A.lt.le.trans g) v (reach_trans A.reach R) M with Y|Z
  · exact D.agree_child hreg U A G B e V s g R M Y.1 Y.2
  obtain ⟨E,H⟩ := Z.site.resolve_left (A.lt.trans_le g).ne'
  have Y := g.eq_or_lt.resolve_right fun h => E.gap _ A.lt h R
  exact (X _ (Y.symm ▸ Z.step) (Y.symm ▸ H)).elim

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainBefore.agree_child
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainBefore.conditional
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainBefore.conditional_lift
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainBefore.no_pin
