import LogicUnity.CrossRepo.JointPinsClosureSlideLower

/-!
# Updating the maximum downward at a sliding successor

On any finite set whose other values lie strictly below q,
replacing a maximum value p by q preserves every positive test.
This only needs a slide at the successor. No assumption on the
reach or the lower diagram of q enters the argument.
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


open JointPinsSuccInsertInduction (CanSlideUp)
variable {F : Finset Ω} {f : Ω → Ω}

theorem slide_top (A : CanSlideUp a p) (w : q ⋖ p) (e : E n x y)
    (M : On F n x y) (H : PosCopy b c F f) (L : ∀ z ∈ F, z ≤ t)
    (U : ∀ z ∈ F, z < t → f z < q) (K : f t = p) :
    E n (Function.update f t q ∘ x) (Function.update f t q ∘ y) := by
  have R := H.keep _ _ _ e M
  have G (i) (h : i < n) := (e.shape.right _ _ h le_rfl).trans_le (L _ (M _ le_rfl).2)
  have J (i) (h : i < n) := (e.shape.le _ h.le).trans_lt (G i h)
  have B (i) (h : i < n) := U _ (M _ h.le).2 (G i h)
  have X : x n ≤ y n := e.shape.le _ le_rfl
  rcases (L _ (M _ le_rfl).2).eq_or_lt with W|W
  case inr =>
    refine R.congr ?_ ?_
    · intro i h
      rcases h.eq_or_lt with rfl|h
      exacts [(Function.update_of_ne (X.trans_lt W).ne _ _).symm,
        (Function.update_of_ne (J _ h).ne _ _).symm]
    intro i h
    rcases h.eq_or_lt with rfl|h
    exacts [(Function.update_of_ne W.ne _ _).symm,(Function.update_of_ne (G _ h).ne _ _).symm]
  have V : (f ∘ y) n = p := (congrArg f W).trans K
  have Y (i) (h : i ≤ n) :
      Function.update (f ∘ y) n q i = (Function.update f t q ∘ y) i := by
    rcases h.eq_or_lt with rfl|h
    · simp [W]
    simp [h.ne,(G i h).ne]
  rcases (X.trans_eq W).eq_or_lt with Z|Z
  case inr =>
    have D := R.weaken le_rfl (U _ (M _ le_rfl).1 Z).le
      (w.lt.trans_eq V.symm).le (fun _ h => B _ h) (.inr rfl)
    rw [Function.update_eq_self] at D
    refine D.congr ?_ Y
    intro i h
    rcases h.eq_or_lt with rfl|h
    exacts [(Function.update_of_ne Z.ne _ _).symm,(Function.update_of_ne (J _ h).ne _ _).symm]
  have T (i) (h : i ≤ n) :
      Function.update (f ∘ x) n q i = (Function.update f t q ∘ x) i := by
    rcases h.eq_or_lt with rfl|h
    · simp [Z]
    simp [h.ne,(J i h).ne]
  by_cases D : ∃ i < n, (f ∘ x) i < (f ∘ y) i
  · have P := slide_lower A w R ((congrArg f Z).trans K) V B D
    have C0 := P.weaken le_rfl (Function.update_self n q (f ∘ x)).le
      (w.lt.trans_eq V.symm).le (fun _ h => B _ h) (.inr rfl)
    rw [Function.update_eq_self] at C0
    exact C0.congr T Y
  have I := update_inc R.shape.right (w.lt.trans_eq V.symm).le B
  refine (E.refl I).congr ?_ Y
  intro i h
  rw [←T i h]
  rcases h.eq_or_lt with rfl|h
  · simp
  rw [Function.update_of_ne h.ne,Function.update_of_ne h.ne]
  exact ((R.shape.le _ h.le).eq_or_lt.resolve_right fun k => D ⟨_,h,k⟩).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.slide_top
