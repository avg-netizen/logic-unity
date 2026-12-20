import LogicUnity.CrossRepo.JointPinsClosureRaiseLast

/-!
# Restoring a moving source after an arbitrary positive copy

The copied row obtained after first changing the source to q
still moves this q. Hence its input is again immediately before
the roof, and the source can be raised back to its original value.
No control over the images of the earlier pairs is required.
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
variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω} {u : Ω}

include hreg in
theorem restore_moving (e : E n x y) (j : i < n) (k : x i < y i)
    (I : InputRigid (o) q) (R : Reach q (x i)) (U : IterSucc m q (x i))
    (H : PosCopy a u F f) (M : On F n x y) (Q : q ∈ F) (Z : f q = q)
    (s : x i ≤ f (y i)) (g : x i < f (x n)) :
    E n (Function.update (f ∘ x) i (x i)) (f ∘ y) := by
  classical
  rcases (iterSucc_le U).eq_or_lt with d|d
  · have K : (f ∘ x) i = x i := by simp [←d,Z]
    have A := H.keep _ _ _ e M
    rwa [show Function.update (f ∘ x) i (x i) = f ∘ x by
      conv_lhs => arg 3; rw [←K]
      exact Function.update_eq_self ..]
  have p : 0 < i := by
    by_contra! r
    obtain rfl := Nat.eq_zero_of_le_zero r
    obtain ⟨_,_,B,_⟩ := finite_motion hreg e j k I R U
    obtain ⟨W,h,G,Y,L⟩ := B {q} (by simpa using d.trans (k.trans (e.shape.right _ _ j le_rfl)))
    have m := Finset.mem_singleton_self q
    exact (L q m (d.trans k)).ne (G.fix _ (Y m) d)
  have A := move_to_rigid hreg e j k I R U
  have D := H.keep _ _ _ A (by
    intro z h
    refine ⟨?_,(M _ h).2⟩
    by_cases b : z = i
    · simpa [b] using Q
    rw [Function.update_of_ne b]
    exact (M _ h).1)
  have b : (f ∘ Function.update x i q) i = q := by simp [Z]
  have J := JointPinsCoreHardWalls.reach_refl (Ω:=Ω) q
  have T : IterSucc 0 q ((f ∘ Function.update x i q) i) := iterSucc_zero.mpr b.symm
  have P : Reach q ((f ∘ Function.update x i q) i) := by rwa [b]
  have l : (f ∘ Function.update x i q) i < (f ∘ y) i := b.trans_lt (d.trans_le s)
  have w := (finite_motion hreg D j l I P T).1
  have r : Reach ((f ∘ Function.update x i q) i) (x i) := by rwa [b]
  have t : x i < (f ∘ Function.update x i q) n := by simpa [j.ne'] using g
  have V := raise_last D p j w r t s
  refine V.congr ?_ (fun _ _ => rfl)
  intro z h
  by_cases c : z = i
  · simp [c]
  simp [c]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.restore_moving
