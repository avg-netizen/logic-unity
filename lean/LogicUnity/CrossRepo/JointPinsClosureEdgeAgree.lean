import LogicUnity.CrossRepo.JointPinsClosureEdgeTest

/-!
# Agreement using the two intervals cut by a pin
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

structure PivotBefore (z d p j r δ : Ω) : Prop extends Pivot z d p j r where
  pins : EarlierSiblings z d j
  cover : ∀ x, p ≤ x → x < j → ∃ b v, b ≤ j ∧ Pivot z d p b v ∧ v ≤ x ∧ x < b ∧
    ChainBefore d v b δ
  right_before : ChainBefore d r j δ

variable (U : QuietObstruction q d t δ) (D : PivotBefore (botElem hreg) d p j r δ)
include U D hreg

theorem PivotBefore.fixed (e : E n x y) (V : y n < δ)
    (H : j ≤ y n) (N : j < y n ∨ ¬Step j) (s : i < n)
    (g : d ≤ p) (b : p ≤ x i) (k : x i < j) (v : j ≤ t) (R : Reach p (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (P : Marked (Response n x y E E) (y n) p p) : x i = y i := by
  obtain ⟨u,a,Y,E,g₀,k₀,W⟩ := D.cover _ b k
  have Z : u < y n ∨ ¬Step u := Y.eq_or_lt.elim (fun e => e.symm ▸ N)
    (fun l => .inl (l.trans_le H))
  have I : EarlierSiblings (o) d u := fun _ c => D.pins _ (c.trans_le Y)
  exact W.fixed hreg U e V (Y.trans H) Z s (g.trans E.low) g₀ k₀ (Y.trans v) M
    (E.mark hreg I e s g₀ R (Y.trans H) Z P)

variable (A : ReachParent p j)
include A

theorem PivotBefore.agree (G : d ≤ p) (B : j ≤ t) (e : E n x y)
    (V : y n < δ) (s : i < n) (g : j ≤ y i) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (L : Marked (Response n x y E E) (y n) p p) (Q : ∀ m ≤ n, x m ≤ p → x m = y m) :
    Marked (Response n x y E E) (y n) j j ∧ ∀ m ≤ n, x m ≤ j → x m = y m := by
  have b := g.trans_lt (e.shape.right _ _ s le_rfl)
  have K (m) (r : m ≤ i) (w : x m < j) : x m = y m := by
    have h := r.trans s.le
    rcases le_or_gt (x m) p with a|a
    · exact Q _ h a
    have y' := r.eq_or_lt.elim (fun z => (congrArg y z).le)
      (fun z => (e.shape.right _ _ z s.le).le)
    exact D.fixed hreg U e V b.le (.inl b) (r.trans_lt s) G a.le w B
      ((reach_trans A.reach R).lower (a.le.trans (e.shape.le _ h)) y') M L
  have J := le_of_not_gt fun h => h.not_ge (g.trans_eq (K _ le_rfl h).symm)
  have T := A.mark e s J R L
  refine ⟨T,?_⟩
  intro m r a
  rcases a.eq_or_lt with t|t
  · exact marked_finite e T r (t.symm ▸ FiniteLayer.base _)
  exact K _ (le_of_not_gt fun h => t.not_ge (J.trans (e.shape.left _ _ h r).le)) t

variable (P : SpineRow (botElem hreg) d p t δ)
include P

theorem PivotBefore.flat (G : d ≤ p) (B : j ≤ t) (N : ¬Step j) : FlatRoof p j := by
  intro n x y e X H i s g
  have V := H.trans_lt (B.trans_lt U.base.bound)
  have h := ((e.shape.right _ _ s le_rfl).trans_eq H).le
  have v := h.trans B
  have M : Marked (Response n x y E E) (y n) d d := by
    by_contra W
    have Y := QuietObstruction.exceptional hreg U e V s (G.trans g) v W
    exact N ⟨_,H ▸ U.immediate hreg Y.motion⟩
  obtain ⟨L,Q⟩ := (P e V s g v (A.reach.lower g h) M).resolve_right
    fun Y => N ⟨_,H ▸ Y.step⟩
  intro m r
  rcases r.eq_or_lt with rfl|r
  · exact X.trans H.symm
  rcases le_or_gt (x m) p with z|z
  · exact Q _ r.le z
  have w := (e.shape.right _ _ r le_rfl).trans_eq H
  exact D.fixed hreg U e V H.ge (.inr N) r G z.le ((e.shape.le _ r.le).trans_lt w)
    B (A.reach.lower (z.le.trans (e.shape.le _ r.le)) w.le) M L

#print axioms PivotBefore.fixed
#print axioms PivotBefore.agree
#print axioms PivotBefore.flat

end LogicUnity.CrossRepo.JointPinsClosure
