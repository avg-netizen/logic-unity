import LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepRepair
import LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorCatalog

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBasePlan
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAncestralCase DotJointPinsReachLimitPivot DotJointPinsReachLimitPlan
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b d q t δ u v k l c : Ω}
variable {F G : Finset Ω} {f : Ω → Ω} {s' : Ω}

structure WeakRepairPacket (z d u k l c t δ : Ω) (F : Finset Ω) where
  test : Finset Ω
  guard : Finset Ω
  contains : F ⊆ test
  guard_mem : guard ⊆ test
  test_range : ∀ a ∈ test, a ∈ F ∨ a ≤ k
  guard_sound : ∀ a ∈ guard, Compatible d a u ∧ AnyMotion z d a
  preserve : ∀ ⦃s f⦄, PosCopy s d test f → (∀ a ∈ test, f a ≤ l) → f d ≤ d →
    (∀ a ∈ guard, a ≤ f a) → OriginMoves d u test f → RowsAtImages z d u t δ test f →
    ∀ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → On F n x y → y n < c →
      E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y)

def WeakRepairPlans (z d u k l c t δ : Ω) :=
  ∀ F : Finset Ω, (∀ a ∈ F, a ≤ l) → Nonempty (WeakRepairPacket z d u k l c t δ F)

noncomputable def WeakRepairPacket.toStandard {z d u k l c t δ : Ω} {F : Finset Ω}
    (P : WeakRepairPacket z d u k l c t δ F) : RepairPacket z d u k l c t δ F :=
  ⟨P.test,P.guard,P.contains,P.guard_mem,P.test_range,P.guard_sound,
    fun {_ _} A B C => P.preserve A B C.le⟩

theorem WeakRepairPlans.toStandard {z d u k l c t δ : Ω}
    (P : WeakRepairPlans z d u k l c t δ) : RepairPlans z d u k l c t δ :=
  fun F L => (P F L).map WeakRepairPacket.toStandard

end LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBasePlan
