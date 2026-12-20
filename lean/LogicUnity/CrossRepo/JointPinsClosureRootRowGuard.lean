import LogicUnity.CrossRepo.JointPinsClosureRootGuardTest
import LogicUnity.CrossRepo.JointPinsClosureRootQuiet
import LogicUnity.CrossRepo.JointPinsClosureChildTest
import LogicUnity.CrossRepo.JointPinsClosureInnerAvoid

/-!
# Row agreement at an arbitrary reached input, including higher roofs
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

/-- Above a marked base d, the test at j and agreement through j
are requested only for inputs reached from j. The roof itself may be higher. -/
def RowGuard (d j t δ : Ω) :=
  ∀ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄ ⦃i : ℕ⦄, E n x y → y n < δ → i < n →
    j ≤ y i → y i ≤ t → Reach j (y i) → Marked (Response n x y E E) (y n) d d →
      Marked (Response n x y E E) (y n) j j ∧ ∀ m ≤ n, x m ≤ j → x m = y m

theorem RowGuard.base (U : QuietObstruction q d t δ) : RowGuard d d t δ := by
  intro n x y i e V s g h _ M
  refine ⟨M,?_⟩
  intro m r u
  have W := U.limit.floor e V s g h
  rcases lt_trichotomy m i with k|rfl|k
  · rcases lt_or_ge (y m) d with L|L
    · exact U.limit.prior e V s g h k L
    have Y := (e.shape.right _ _ k s.le).le.trans h
    have E := le_antisymm u (U.limit.floor e V (k.trans s) L Y)
    exact marked_finite e M r (E.symm ▸ FiniteLayer.base _)
  · exact marked_finite e M r ((le_antisymm u W).symm ▸ FiniteLayer.base _)
  exact (u.not_gt (W.trans_lt (e.shape.left _ _ k r))).elim

theorem RowGuard.restrict (D : RowGuard d j t δ) (g : d ≤ j)
    (R : Reach j l) (v : l < δ) (B : l ≤ t)
    (L : j = k ∨ j ⋖ k) (N : ¬AnyMotion z' d k) : RootGuard z' d j k l := by
  refine ⟨g,L,R,N,?_⟩
  intro n x y i e _ V s G M
  have H := (e.shape.right _ _ s le_rfl).le.trans V
  obtain ⟨P,T⟩ := D e (V.trans_lt v) s G (H.trans B) (R.lower G H) M
  refine ⟨P,?_⟩
  intro a b w
  rcases le_or_gt (x a) j with h|h
  · exact T _ b h
  have F : FiniteLayer j k := L.elim (fun r => r ▸ FiniteLayer.base _)
    (fun W => (FiniteLayer.base j).next W)
  exact marked_finite e P b (F.lower h.le w)

include hreg in
theorem RowGuard.unconditional (D : RowGuard d j t δ) (U : QuietObstruction q d t δ)
    (g : d < j) (N : ¬AnyMotion (o) d j)
    (e : E n x y) (V : y n < δ) (s : i < n) (G : j ≤ y i)
    (Y : y i ≤ t) (R : Reach j (y i)) :
    Marked (Response n x y E E) (y n) j j ∧ ∀ a ≤ n, x a ≤ j → x a = y a := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder j
  apply D e V s G Y R
  by_contra M
  have X := QuietObstruction.exceptional hreg U e V s (g.le.trans G) Y M
  exact N ⟨_,pull_reach hreg X.motion R g H⟩

include hreg in
theorem RowGuard.control (D : RowGuard d j t δ) (U : QuietObstruction q d t δ)
    (g : d < j) (N : ¬AnyMotion (o) d j) (R : Reach j l) (B : l ≤ t) :
    RootControl j j l := by
  refine ⟨Or.inl rfl,R,?_⟩
  intro n x y i e _ V s G
  have Y := (e.shape.right _ _ s le_rfl).le.trans V
  exact D.unconditional hreg U g N e ((V.trans B).trans_lt U.base.bound) s G
    (Y.trans B) (R.lower G Y)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RowGuard.base
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RowGuard.restrict
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RowGuard.unconditional
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RowGuard.control
