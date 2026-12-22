import LogicUnity.CrossRepo.JointPinsOpusRestart
import LogicUnity.CrossRepo.JointPinsRaiseMaximum
import LogicUnity.CrossRepo.JointPinsRoofTypes

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitFlexiblePrefix
open JointPins SubtleOmega
open JointPinsOpusRestart
open JointPinsRoom JointPinsSlidingDichotomy
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b u v : Ω} {n i : ℕ} {x y : ℕ → Ω}
variable {F : Finset Ω} {f : Ω → Ω}

/-- A left terminal can descend within one reach interval with a
fixed finite proper prefix, even when the two actual successor
roofs do not reach each other. -/
theorem lower_left_terminal_in_reach_interval
    (e : E n x y) (R : Reach u v) (A : u ≤ a) (B : a ≤ x n) (K : x n ≤ v)
    (L : ∀ i < n, x i < u) (N : x n < y n)
    (Z : 0 < n) :
    At n x y a (y n) := by
  classical
  let S := (Finset.range n).image x
  have SL (p) (m : p ∈ S) : p < u := by
    obtain ⟨r,rr,rfl⟩ := Finset.mem_image.mp m
    exact L _ (Finset.mem_range.mp rr)
  have Memb (i) (h : i < n) : x i ∈ S ∧ x i ∈ S := ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr h),Finset.mem_image_of_mem _ (Finset.mem_range.mpr h)⟩
  have Base : At n x x u u := by
    apply E.refl
    intro i j H J
    rcases J.eq_or_lt with rfl|J
    · rw [Function.update_self,Function.update_of_ne H.ne]
      exact L _ H
    rw [Function.update_of_ne (H.trans J).ne,Function.update_of_ne J.ne]
    exact e.shape.left _ _ H J.le
  have Move := (interval_type R SL A B K n x x Z Memb).mpr Base
  exact Move.comp (show At n x y (x n) (y n) from At.source e)

#print axioms lower_left_terminal_in_reach_interval
end LogicUnity.CrossRepo.DotJointPinsReachLimitFlexiblePrefix
