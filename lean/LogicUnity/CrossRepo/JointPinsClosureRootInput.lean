import LogicUnity.CrossRepo.JointPinsClosureShiftFixed

/-!
# A moving base with cofinally many tests below it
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

/-- Protection below j is needed on a cofinal set of support bounds.
The condition on high rows is stated only for their named entries. -/
structure ControlledBase (q d a p c t δ b r u w v j : Ω) : Prop extends
    MovingPoint hreg q d a p c t δ b r u w v j where
  tests : ∀ z, u ≤ z → z < j → ∃ y, z ≤ y ∧ y < j ∧ BlockThrough d u y j
  high_rows : ∀ ⦃k : Ω⦄ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄ ⦃i : ℕ⦄, j ⋖ k →
    E n x y → k < y n → y n < δ → (∀ z < y n, j ≤ z → Reach j z) →
    i < n → j ≤ y i → Marked (Response n x y E E) (y n) j j ∧
      ∀ m ≤ n, x m ≤ k → x m = y m

theorem MovingBase.controlled (D : MovingBase hreg q d a p c t δ b r u w v j) :
    ControlledBase hreg q d a p c t δ b r u w v j :=
  ⟨D.toMovingPoint,fun _ g h => ⟨_,le_rfl,h,D.tested _ g h⟩,
    fun {_ _ _ _ _} => D.guard_high_on hreg⟩

variable (D : ControlledBase hreg q d a p c t δ b r u w v j)
include D

theorem ControlledBase.guard_high_on (H : j ⋖ k) (e : E n x y) (K : k < y n)
    (b : y n < δ) (R : ∀ z < y n, j ≤ z → Reach j z) (s : i < n) (Y : j ≤ y i) :
    Marked (Response n x y E E) (y n) j j ∧ ∀ m ≤ n, x m ≤ k → x m = y m :=
  D.high_rows H e K b R s Y

theorem ControlledBase.guard_high (H : j ⋖ k) (e : E n x y) (K : k < y n)
    (R : Reach j (y n)) (s : i < n) (Y : j ≤ y i) :
    Marked (Response n x y E E) (y n) j j ∧ ∀ m ≤ n, x m ≤ k → x m = y m :=
  D.high_rows H e K ((D.capped hreg R).trans_lt (D.bound hreg)) (fun _ v h => R.lower h v.le) s Y

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingBase.controlled
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.guard_high_on
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledBase.guard_high
