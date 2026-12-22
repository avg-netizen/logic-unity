import LogicUnity.CrossRepo.DotJointPinsReachLimitIntrinsicFlex
import LogicUnity.CrossRepo.DotJointPinsReachLimitHorizonAge

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitShortHorizonFlex
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitFlexibleInput
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b c d k q r t δ j : Ω}

include hreg in
/-- If the horizon is just the safe successor, no test
supported at or below it can anchor that horizon when all
incoming families are flexible. The ambient anchor may still
use points strictly past the horizon. -/
theorem intrinsic_flex_refutes_short_horizon_test
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (B : a < t)
    (Earlier : EarlierSourceTests (o) d c t δ) (Ac : a < c)
    (Rows : ∀ z < a, ¬Step z → AnyMotion (o) d z → SourceRow (o) d z t δ)
    (K : a ⋖ k) (Cof : ∀ b, PinnedFrom d b a → LimitInputs b a)
    (Pin : IncomingPin d a) (Dr : d ≤ r) (Ra : r < a)
    (H : b ≤ k) : ¬AnchorTest d r k b := by
  classical
  rintro ⟨F,FL,FT⟩
  obtain ⟨v,w,f,Va,_,_,Wa,Fa,Fk,Fixed,Pos⟩ :=
    flexible_input_cut hreg U M B Earlier Ac Rows K Pin Cof (fun _ m => (FL _ m).trans H)
  have P : PosCopy a d F f := ⟨Pos.mono,fun z m L => Fixed _ (L.trans_le M.choose_spec.1.le),
    Pos.bound,Pos.keep⟩
  have D := (Fixed _ M.choose_spec.1).trans_le Dr
  have R := (Fixed _ Ra).ge
  exact (Wa.trans K.lt).not_ge ((FT (Finset.Subset.refl _) P D R).trans_eq Fk)

include hreg in
theorem short_horizon_anchor_uses_external_support
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (B : a < t)
    (Earlier : EarlierSourceTests (o) d c t δ) (Ac : a < c)
    (Rows : ∀ z < a, ¬Step z → AnyMotion (o) d z → SourceRow (o) d z t δ)
    (K : a ⋖ k) (Cof : ∀ b, PinnedFrom d b a → LimitInputs b a)
    (Pin : IncomingPin d a) (Dr : d ≤ r) (Ra : r < a)
    (A : AnchoredBefore d r k j) :
    ∃ roof, k < roof ∧ roof < j ∧ AnchorTest d r k roof := by
  obtain ⟨roof,J,T⟩ := A
  exact ⟨roof,lt_of_not_ge (fun H =>
    intrinsic_flex_refutes_short_horizon_test hreg U M B Earlier Ac Rows K Cof Pin Dr Ra H T),J,T⟩

#print axioms intrinsic_flex_refutes_short_horizon_test
#print axioms short_horizon_anchor_uses_external_support
end LogicUnity.CrossRepo.DotJointPinsReachLimitShortHorizonFlex
