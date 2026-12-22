import LogicUnity.CrossRepo.JointPinsClosureSourceFixed

/-!
# Inheritance of the original pin through a child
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

structure SourceChild (z d p j t δ l : Ω) : Prop where
  parent : ReachParent p j
  nonstep : ¬Step j
  row : SourceRow z d j t δ
  flat : FlatRoof p j
  longer : j < l
  top : IsGreatest {v | Reach j v} l
  bound : l ≤ t
  test : (∀ r, SourcePivot d p j r → AnchorTest d r j l) ∨ IncomingPin d j

variable (U : QuietObstruction q d t δ) (D : SourceBefore (botElem hreg) d p j δ)
include U D hreg
variable (A : ReachParent p j)
include A

theorem SourceBefore.agree (G : d ≤ p) (B : j ≤ t) (e : E n x y)
    (V : y n < δ) (s : i < n) (g : j ≤ y i) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (L : SourceMark d p n x y) (Q : ∀ m ≤ n, x m ≤ p → x m = y m) :
    SourceMark d j n x y ∧ ∀ m ≤ n, x m ≤ j → x m = y m := by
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
  have T := A.mark e s J R L.here
  refine ⟨L.extend hreg A T,?_⟩
  intro m r a
  rcases a.eq_or_lt with t|t
  · exact marked_finite e T r (t.symm ▸ FiniteLayer.base _)
  exact K _ (le_of_not_gt fun h => t.not_ge (J.trans (e.shape.left _ _ h r).le)) t

variable (P : SourceRow (botElem hreg) d p t δ)
include P

theorem SourceBefore.flat (G : d ≤ p) (B : j ≤ t) (N : ¬Step j) : FlatRoof p j := by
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

theorem SourceBefore.row (G : d ≤ p) (B : j ≤ t) : SourceRow (o) d j t δ := by
  intro n x y i e V s g v R M
  rcases P e V s (A.lt.le.trans g) v (reach_trans A.reach R) M with ⟨L,Q⟩|X
  case inr =>
    obtain ⟨a,h,T,N⟩ := X.unmarked
    exact Or.inr ⟨X.step,X.active,a,h.trans A.lt.le,T,N⟩
  exact Or.inl (D.agree hreg U A G B e V s g R M L Q)

theorem SourceBefore.child (B : j ≤ t) (G : d ≤ p) (X : ¬Step j) :
    ∃ l, SourceChild (o) d p j t δ l := by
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
  have Y := D.row hreg U A P G B
  refine ⟨l,A,X,Y,L,H.lt.trans_le b,R,B',?_⟩
  apply or_iff_not_imp_right.mpr
  intro N u Q
  have T := Y.plain hreg N A.no_cofinal
  exact (Q.band hreg P A B).test hreg U T A G (D.right_before _ Q)
    (D.stop _ Q.low Q.high _ le_rfl (.inr X)) L R B'

#print axioms SourceBefore.agree
#print axioms SourceBefore.flat
#print axioms SourceBefore.row
#print axioms SourceBefore.child

end LogicUnity.CrossRepo.JointPinsClosure
