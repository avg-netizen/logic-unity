import LogicUnity.CrossRepo.JointPinsClosureFiniteFloor

/-!
# Compression or an exact lower pin

For a moved position with finite output, a failure to compress earlier
positions below q generates an exact image strictly below the output.
The corresponding input can be chosen at or above the original output.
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


variable {i : ℕ}

theorem compress_without_mark (k : b < p) (r : p ≤ y n)
    (D : ∀ z, b ≤ z → z < p → ¬Marked (Response n x y E E) (y n) q z) :
    Compresses (Response n x y E E) (y n) q p := by
  classical
  intro F L
  let A := insert b (F.filter (· < p))
  have m : A.Nonempty := Finset.insert_nonempty _ _
  let z := A.max' m
  have v : b ≤ z := A.le_max' _ (Finset.mem_insert_self _ _)
  have l : z < p := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt k) (fun e => (Finset.mem_filter.mp e).2)
  have H := D z v l
  unfold Marked at H
  push Not at H
  obtain ⟨B,f,Y,Z,U⟩ := H (insert z F) (by
    intro t h
    exact (Finset.mem_insert.mp h).elim (fun e => e.trans_lt (l.trans_le r)) (L t))
  have V : F ⊆ B := fun _ m => Z (Finset.mem_insert_of_mem m)
  refine ⟨B,f,Y,V,?_⟩
  intro u h j
  have t : u ≤ z := A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h,j⟩))
  rcases t.eq_or_lt with g|g
  · exact (congrArg f g).trans_lt U
  exact (Y.mono _ (V h) _ (Z (Finset.mem_insert_self _ _)) g).trans U

theorem no_mark_below (e : E n x y) (j : i ≤ n) (h : b < y i) :
    ¬Marked (Response n x y E E) (y n) (x i) b := by
  classical
  rcases j.eq_or_lt with rfl|j
  · rintro ⟨A,L,H⟩
    obtain ⟨f,V⟩ := e.respond (insert b A)
      (fun _ k => (Finset.mem_insert.mp k).elim (fun z => z.trans_lt h) (L _))
    exact (H _ _ V (Finset.subset_insert _ _)).not_gt
      (V.bound _ (Finset.mem_insert_self _ _))
  exact no_mark_under_pin e j h

theorem FiniteLayer.compress_or_exact (U : FiniteLayer q (x i)) (e : E n x y)
    (j : i ≤ n) (k : x i < y i) :
    Compresses (Response n x y E E) (y n) q (y i) ∨
    ∃ b v, x i ≤ b ∧ b < y i ∧ q ≤ v ∧ v < x i ∧ ExactImage n x y v b := by
  classical
  refine or_iff_not_imp_left.mpr ?_
  intro K
  by_contra! D
  refine K (compress_without_mark k (j.eq_or_lt.elim (fun t => (congrArg y t).le)
    (fun t => (e.shape.right _ _ t le_rfl).le)) ?_)
  intro b h l M
  obtain ⟨v,g,u,V⟩ := U.exact_image M (no_mark_below e j l)
  exact D b v h l g u V

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteLayer.compress_or_exact
