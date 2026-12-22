import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyOuterMotion
import LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepOuterMotion
import LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalDirect

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyCofinal
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitRows DotJointPinsReachLimitMark DotJointPinsReachLimitPlan
open DotJointPinsReachLimitCofinalDirect DotJointPinsReachLimitNonstepOuterMotion DotJointPinsReachLimitAllOriginFloor DotJointPinsReachLimitPlainRows
open DotJointPinsReachLimitRowsOnlyOuterMotion
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d q t δ j w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

theorem cofinal_origins_outgoing_from_rows (Act : AnyMotion (o) d j)
    (C : ∀ a < j, ∃ b, a < b ∧ PinnedFrom d b j)
    (Q : ReachCofinal j j) (U : QuietObstruction q d t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (h : j < w) (W : w ≤ y i) (K : w ⋖ k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a)
    (Y : Marked (Response n x y E E) (y n) j w)
    (N : ∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z) :
    DirectPin j w k := by
  apply cofinal_motions_supply_outgoing hreg (lt_of_le_of_lt (botElem_le hreg _) Act.choose_spec.1) h K
  intro a L
  obtain ⟨b,G,Pin⟩ := C _ L
  exact ⟨b,G,Pin.lt,all_origin_rise_from_rows hreg Pin Q Act U Rows e V s R B h W K Md Marks Y N⟩

#print axioms cofinal_origins_outgoing_from_rows
end LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyCofinal
