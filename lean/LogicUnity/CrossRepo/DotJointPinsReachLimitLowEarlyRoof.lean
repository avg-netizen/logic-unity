import LogicUnity.CrossRepo.DotJointPinsReachLimitInteriorHorizonSplit
import LogicUnity.CrossRepo.DotJointPinsReachLimitEarlyGeometry

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitLowEarlyRoof
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitEarlyGeometry DotJointPinsReachLimitGeometryWindow
open DotJointPinsReachLimitInteriorExact DotJointPinsReachLimitLowExactClip
open DotJointPinsReachLimitLowForcedRise DotJointPinsReachLimitInteriorHorizonSplit
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a d q t δ j l w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
/-- If the exact low roof lies inside the actual reach
horizon and in the already built window, the nonstep case
is impossible. Its last reach parent is active, so the old
child's flatness would already forbid the canonical move. -/
theorem exact_low_earlier_roof_inside_horizon_is_adjacent
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (Early : EarlierSourceGeometry (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i))
    (Y : y i ≤ t) (YL : y n ≤ l) (YT : y n ≤ t) (YJ : y n < j)
    (AW : a < w) (WY : w ≤ y i) (K : w ⋖ k) (KY : k < y n)
    (P : DirectPin a w k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Ex : ExactDrop a w n x y) : k ⋖ y n := by
  have XL := (e.shape.le _ le_rfl).trans YT
  obtain ⟨r,AR,RW,Par⟩ := exact_low_roof_inside_horizon_has_earlier_reach_parent hreg U M Q
    Top Rows e V s R Y XL AW WY K KY P YL Md Marks Ex
  have Wm := P.active hreg M AW
  have Rd := M.choose_spec.1.trans_le AR
  have Rw := Par.reach.lower RW (K.lt.le.trans KY.le)
  have Rm := (ChainActive.before hreg (.inr Wm) Rw Rd.le).resolve_left Rd.ne'
  have St : Step (y n) := by
    by_contra N
    obtain ⟨l',Geo⟩ := Early _ YJ N _ (.inr Rm) Par
    have Quiet := Geo.flat.quiet hreg Par.reach
      (U.quiet_at hreg Rm.choose_spec (Par.lt.le.trans YT))
    obtain ⟨E,_⟩ := low_exact_interior_canonical_row hreg U M Q Rows e V s R AW WY YT Md Marks Ex
    exact AW.ne (Quiet _ _ _ E rfl 1 (by decide) (U.limit.1.le.trans M.choose_spec.1.le))
  exact low_exact_successor_roof_is_adjacent_to_hinge hreg U M Q Rows e V s R YT AW WY
    K KY P Md Marks Ex St

#print axioms exact_low_earlier_roof_inside_horizon_is_adjacent
end LogicUnity.CrossRepo.DotJointPinsReachLimitLowEarlyRoof
