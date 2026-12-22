import LogicUnity.CrossRepo.DotJointPinsReachLimitFixedChildResponse
import LogicUnity.CrossRepo.DotJointPinsReachLimitFlexiblePrefix

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitFlexibleLongKeep
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitFlexibleOutput
open DotJointPinsReachLimitFixedChildResponse DotJointPinsReachLimitFlexiblePrefix
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ a c k u h l : Ω} {n i : ℕ} {x y : ℕ → Ω}
variable {F : Finset Ω} {f : Ω → Ω}

theorem roof_after_fixed_successor_slot
    (K : a ⋖ k) (e : E n x y) (s : i < n) (X : x i = a) (Y : y i = a)
    (H : k < y n) : k < x n := by
  classical
  have A := X.symm.trans_lt (e.shape.left _ _ s le_rfl)
  refine (le_of_not_gt (K.2 A)).lt_of_ne fun E => ?_
  let F : Finset Ω := {a,k}
  obtain ⟨f,P⟩ := e.respond F (by
    intro x m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    exact m.elim (fun E => E.trans_lt (K.lt.trans H)) (fun E => E.trans_lt H))
  have aF : a ∈ F := by simp [F]
  have T := (congrArg f Y).symm.trans ((P.pin _ s.le (Y.symm ▸ aF)).trans X)
  exact K.2 (T.symm.trans_lt (P.mono _ (by simp [F]) _ (by simp [F]) K.lt))
    ((P.bound k (by simp [F])).trans_eq E.symm)

include hreg in
theorem long_keep_with_proper_hinge
    (U : QuietObstruction q d t δ) (Ma : AnyMotion (o) d a) (Mu : AnyMotion (o) d u)
    (G : Compatible d u a) (H : u ⋖ h) (HA : h < a)
    (Origin : ∀ z, NeedsPin d u z → PinnedFrom d z a)
    (K : a ⋖ k) (Na : ¬Step a) (KL : k ≤ l) (T : l ≤ t) (Rl : Reach u l)
    (Child : EarlierSourceTests (o) d c t δ) (Ac : a < c)
    (Rows : ∀ z < a, ¬Step z → AnyMotion (o) d z → SourceRow (o) d z t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (Y : y i = a ∨ y i = k)
    (KY : k < y n) (YL : y n ≤ l)
    (On : On F n x y) (Ord : OrderOn F f)
    (FA : f a = u) (FK : f k = h)
    (Id : ∀ z, z ≠ a → z ≠ k → f z = z)
    (NoOut : ∀ j < n, (x j = a ∨ x j = k) → x j = y j) :
    E n (f ∘ x) (f ∘ y) := by
  classical
  have Output (j) (L : j < n) (P : y j = a ∨ y j = k) : x j = y j := by
    rcases P with p|p
    · exact long_row_agrees_through_input_output hreg U Ma (K.le.trans (KL.trans T))
        Child Ac Na Rows K KY e V L p _ L.le ((e.shape.le _ L.le).trans_eq p)
    exact row_agrees_through_safe_successor_output hreg U Ma (KL.trans T)
      Child Ac Na Rows K e V L p _ L.le ((e.shape.le _ L.le).trans_eq p)
  have Xk : k < x n := by
    have E := Output _ s Y
    rcases Y with A|B
    · exact roof_after_fixed_successor_slot K e s (E.trans A) A KY
    exact ((E.trans B).symm.trans_lt (e.shape.left _ _ s le_rfl))
  have FY : f (y n) = y n := Id _ (K.lt.trans KY).ne' KY.ne'
  have FX : f (x n) = x n := Id _ (K.lt.trans Xk).ne' Xk.ne'
  refine unfold_E.mpr ⟨image_shape e.shape Ord On,?_⟩
  intro G' LF
  have L : ∀ z ∈ G', z < y n := fun _ m => (LF _ m).trans_eq FY
  obtain ⟨g,Q,Fix⟩ := fixed_child_response_at_hinge_output hreg U Ma Mu G H HA Origin
    K Na KL T Rl Child Ac Rows e V s Y KY YL L
  refine ⟨g,Q.mono,?_,?_,fun _ m => (Q.bound _ m).trans_eq FX.symm,Q.keep⟩
  · intro z m L
    by_cases Kx : x 0 = a ∨ x 0 = k
    · have P := Kx.elim (fun E => ((congrArg f E).trans FA).le.trans H.le)
        (fun E => ((congrArg f E).trans FK).le)
      exact Fix _ m (L.le.trans P)
    push Not at Kx
    exact Q.fix _ m (L.trans_eq (Id _ Kx.1 Kx.2))
  · intro z L m
    rcases L.eq_or_lt with rfl|L
    · exact (lt_irrefl _ (LF _ m)).elim
    by_cases Yz : y z = a ∨ y z = k
    · have E := Output _ L Yz
      have H := Yz.elim (fun E => ((congrArg f E).trans FA).le.trans ‹u ⋖ h›.le)
        (fun E => ((congrArg f E).trans FK).le)
      exact (Fix _ m H).trans ((congrArg f E).symm)
    push Not at Yz
    have Xz : x z ≠ a ∧ x z ≠ k := ⟨fun e => Yz.1 ((NoOut _ L (.inl e)).symm.trans e),
      fun e => Yz.2 ((NoOut _ L (.inr e)).symm.trans e)⟩
    have m' : y z ∈ G' := Id _ Yz.1 Yz.2 ▸ m
    exact (congrArg g (Id _ Yz.1 Yz.2)).trans ((Q.pin _ L.le m').trans (Id _ Xz.1 Xz.2).symm)

#print axioms long_keep_with_proper_hinge
end LogicUnity.CrossRepo.DotJointPinsReachLimitFlexibleLongKeep
