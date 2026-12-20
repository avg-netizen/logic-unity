import LogicUnity.CrossRepo.JointPinsClosureFixedTest

/-!
# Fixed responses at an open finite layer

A fixed proper input anywhere in the finite layer admits responses
fixing the base. For nontrivial rows this is forced by a finite test.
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


open JointPinsFiniteGapRigidity
variable {i : ℕ}

include hreg in
theorem FixedTest.below (V : FixedTest n x y b) (e : E n x y)
    (D : FiniteFloor (o) q) (U : FiniteLayer q b) (h : b < y n) :
    FixedTest n x y q ∨ (b ⋖ y n ∧ Compresses (Response n x y E E) (y n) q b) := by
  obtain ⟨m,T⟩ := U
  induction m generalizing b with
  | zero =>
    obtain rfl := iterSucc_zero.mp T
    exact .inl V
  | succ m ih =>
    obtain ⟨t,G,w⟩ := T
    rcases V.pred hreg e D ⟨m,G⟩ w h with W|C'
    · exact .inl ((ih W (w.lt.trans h) G).resolve_right fun s => s.1.2 w.lt h)
    exact .inr ⟨V.immediate hreg e D ((show FiniteLayer q t from ⟨m,G⟩).next w)
      ((iterSucc_le G).trans_lt w.lt) h C',C'⟩

theorem OpenSlide.fixed_test (D : OpenSlide (o) q p a)
    (e : E n x y) (j : i < n) (U : FiniteLayer q (y i)) (k : x i = y i) :
    FixedTest n x y q ∨ ∀ z ≤ n, x z = y z := by
  have F := fixed_test_of_pin e j k
  exact (F.below hreg e (D.floor hreg) U (e.shape.right _ _ j le_rfl)).imp_right
    (fun v => D.fixed_immediate hreg e j U k v.1 v.2)

theorem OpenSlide.fixed (D : OpenSlide (o) q p a) (e : E n x y) (j : i < n)
    (U : FiniteLayer q (y i)) (k : x i = y i) : ExactImage n x y q q := by
  rcases D.fixed_test hreg e j U k with F|Z
  · exact F.exact e
  intro G low
  exact ⟨id,⟨fun _ _ _ _ h => h,fun _ _ _ => rfl,fun _ h _ => (Z _ h).symm,
    fun _ m => (low _ m).trans_eq (Z _ le_rfl).symm,fun _ _ _ H _ => H⟩,rfl⟩

theorem OpenSlide.after_fixed (D : OpenSlide (o) q p a) (e : E n x y) (j : i < n)
    (U : FiniteLayer q (y i)) (k : x i = y i)
    (h : s ≤ n) (W : FiniteLayer q (x s)) : x s = y s := by
  rcases D.fixed_test hreg e j U k with ⟨F,L,H⟩|Z
  · exact marked_finite e ⟨F,L,fun _ _ R m => (H _ _ R m).ge⟩ h W
  exact Z _ h

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.OpenSlide.fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.OpenSlide.after_fixed
