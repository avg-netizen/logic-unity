import LogicUnity.CrossRepo.JointPinsClosureFiniteShift
import LogicUnity.CrossRepo.JointPinsClosureWindowCut

/-!
# Preserving a row with every proper input below a translated block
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

variable (D : FiniteShift j r f)
include D

omit [WellFoundedLT Ω] in
theorem FiniteShift.range (L : FiniteLayer j k) (A : r < j) (N : ¬Step j)
    (h : j ≤ l) (t : l ≤ k) : r ≤ f l ∧ f l ≤ f k ∧ f l ≤ l := by
  obtain ⟨_,M⟩ := L.lower h t
  obtain ⟨_,T⟩ := L
  exact ⟨iterSucc_le (D.shift M),
    iterSucc_mono (((span_of_steps M).end_le t).max_steps T) (D.shift M) (D.shift T),
    (D.below ⟨_,T⟩ A N _ t).le.trans h⟩

theorem FiniteShift.unpinned (L : LiftableRoof u j) (U : Reach u k)
    (V : Reach j k) (R : Reach r (f k)) (g : u ≤ r) (T : FiniteLayer j k)
    (A : r < j) (N : ¬Step j) (O : OrderOn F f) (G : ∀ z ∈ F, z < j → z < r)
    (e : E n x y) (m : On F n x y) (b : y n ≤ k)
    (B : ∀ i < n, y i < j) : E n (f ∘ x) (f ∘ y) := by
  classical
  have H := image_shape e.shape O m
  have Q (W : At n x y (f (x n)) (f (y n))) : E n (f ∘ x) (f ∘ y) := by
    apply E.congr W
    · intro i h
      rcases h.eq_or_lt with rfl|h
      · exact Function.update_self ..
      rw [Function.update_of_ne h.ne]
      exact (D.fix _ ((e.shape.le _ h.le).trans_lt (B _ h))).symm
    intro i h
    rcases h.eq_or_lt with rfl|h
    · exact Function.update_self ..
    rw [Function.update_of_ne h.ne]
    exact (D.fix _ (B _ h)).symm
  have X := e.shape.le _ le_rfl
  rcases lt_or_ge (y n) j with t|t
  · apply Q
    rw [D.fix _ (X.trans_lt t),D.fix _ t]
    exact At.source e
  have Z := D.range T A N t b
  have P (i) (h : i < n) := G _ (m _ h.le).2 (B _ h)
  rcases lt_or_ge (x n) j with K|K
  · apply Q
    have Y := D.fix _ K
    exact e.weaken Y.ge (H.le _ le_rfl) Z.2.2
      (fun _ i => (P _ i).trans_le Z.1) (.inr Y)
  have Y := (D.range T A N K (X.trans b)).1
  have R' := R.lower Z.1 Z.2.1
  rcases (Nat.zero_le n).eq_or_lt with h|h
  · subst n
    have E' : Reach (f (x 0)) (f (y 0)) := by
      rcases K.eq_or_lt with q|q
      · rwa [←q,D.base]
      have J : Reach (x 0) (y 0) := e.congr (fun _ v => by rw [Nat.eq_zero_of_le_zero v])
        (fun _ v => by rw [Nat.eq_zero_of_le_zero v])
      have W := X.eq_or_lt.resolve_right fun w => (T.lower K (X.trans b)).no_reach q w J
      rw [W]
      exact JointPinsCoreHardWalls.reach_refl _
    exact E.congr E' (fun _ v => by rw [Nat.eq_zero_of_le_zero v]; rfl)
      (fun _ v => by rw [Nat.eq_zero_of_le_zero v]; rfl)
  by_cases C' : ∃ i < n, u ≤ y i
  · obtain ⟨i,h',t'⟩ := C'
    have M := shorten_terminal e h (V.lower t b) K B le_rfl le_rfl t
    have E' := L.proper _ _ _ M (Function.update_self ..) i h'
      (by rwa [Function.update_of_ne h'.ne])
    have I := update_inc e.shape.left (Y.trans ((D.range T A N K (X.trans b)).2.2))
      (fun i l => (e.shape.le _ l.le).trans_lt (P i l))
    have E'' : At n x y r (f (y n)) := by
      refine ((E.refl I).lift (c:=f (y n)) (by simpa using R')).congr (fun _ _ => rfl) ?_
      intro i l
      rcases l.eq_or_lt with rfl|l
      · simp
      simpa [l.ne] using E' _ l.le
    exact Q (E''.weaken h Y (H.le _ le_rfl) le_rfl (fun _ i => (P _ i).trans_le Z.1))
  push Not at C'
  exact Q (shorten_terminal e h (U.lower (L.lt.le.trans t) b) (L.lt.le.trans K)
    C' (g.trans Y) (H.le _ le_rfl) Z.2.2)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteShift.range
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteShift.unpinned
