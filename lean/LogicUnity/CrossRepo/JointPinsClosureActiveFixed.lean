import LogicUnity.CrossRepo.JointPinsClosureActiveResponse

/-!
# Restoring a fixed active pair

A fixed active proper occurrence supplies the bounded recursive pin.
If the only such point is q it is already fixed, and if a terminal
point is active the row is reflexive.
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


variable {r : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

theorem ActiveCopy.fixed_above (B : ActiveCopy (o) q p d c r F f)
    (D : OpenSlide (o) q p a) (L : ∀ z < d, ∃ v, z < v ∧ v < d)
    (J : ∀ u < c, ActiveReset (o) q p d u)
    (e : E n x y) (M : On F n x y)
    (j : i < n) (U : ActivePin (o) q (y i)) (k : x i = y i)
    (g : q < y i) (X : ¬ActivePin (o) q (x n)) (Y : ¬ActivePin (o) q (y n)) :
    E n (activeReset (o) q f ∘ x) (activeReset (o) q f ∘ y) := by
  have E' := B.copy.keep _ _ _ e M
  have Z := (D.fixed hreg e j U.1 k).map e
    (g.trans (e.shape.right _ _ j le_rfl)) B.copy M B.root
  rw [B.fixed] at Z
  have T := B.inside hreg (D.floor hreg) D.step L U (M _ j.le).2
  have R := (le_of_not_gt (D.step.2 g)).trans (B.lower (M _ j.le).2 U.1)
  have V := J _ (B.copy.bound _ (M _ le_rfl).1)
  exact B.exchange hreg D e M j U k X Y
    (V.response hreg D.step E' j (congrArg f k) R T Z)

theorem ActiveCopy.fixed_pair (B : ActiveCopy (o) q p d c r F f)
    (D : OpenSlide (o) q p a) (L : ∀ z < d, ∃ v, z < v ∧ v < d)
    (J : ∀ u < c, ActiveReset (o) q p d u)
    (e : E n x y) (M : On F n x y)
    (j : i < n) (U : ActivePin (o) q (y i)) (k : x i = y i) :
    E n (activeReset (o) q f ∘ x) (activeReset (o) q f ∘ y) := by
  classical
  by_cases K : ActivePin (o) q (x n) ∨ ActivePin (o) q (y n)
  · have Z := D.active_identity hreg e j U k K
    have T := image_shape e.shape (active_order (o) B.toRootMap) M
    exact (E.refl T.left).congr (fun _ _ => rfl) (fun _ h => congrArg _ (Z _ h))
  push Not at K
  by_cases W : ∃ s < n, ActivePin (o) q (y s) ∧ q < y s
  · obtain ⟨s,h,V,l⟩ := W
    exact B.fixed_above hreg D L J e M h V (D.active_rigid hreg e j U k h (.inr V))
      l K.1 K.2
  have Y (s) (h : s ≤ n) : f (y s) = activeReset (o) q f (y s) := by
    rcases h.eq_or_lt with rfl|h
    · exact (active_out K.2).symm
    by_cases P : ActivePin (o) q (y s)
    · have Z := P.1.le.eq_or_lt.resolve_right (fun t => W ⟨s,h,P,t⟩)
      exact ((congrArg f Z.symm).trans B.fixed).trans (Z.trans (active_in P).symm)
    exact (active_out P).symm
  refine (B.copy.keep _ _ _ e M).congr ?_ Y
  intro s h
  rcases h.eq_or_lt with rfl|h
  · exact (active_out K.1).symm
  by_cases P : ActivePin (o) q (x s)
  · simpa [D.active_rigid hreg e j U k h (.inl P)] using Y _ h.le
  exact (active_out P).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ActiveCopy.fixed_pair
