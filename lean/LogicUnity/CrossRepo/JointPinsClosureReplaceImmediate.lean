import LogicUnity.CrossRepo.JointPinsClosureQuietTest

/-!
# Replacing the last proper output on an immediate roof

The replacement only needs responses that send all earlier
points below the substitute output and still preserve the
positive tests after the last value changes.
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


variable {i : ℕ} {r : Ω}

theorem replace_immediate (e : E n x y) (j : i < n) (h : 0 < i)
    (w : y i ⋖ y n) (b : r < x n) (u : r ≤ y i) (L : ∀ s < i, x s < r)
    (H : ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, Response n x y E E F f ∧ (∀ z ∈ F, z < y i → f z < r) ∧
        ∀ m a b, E m a b → On F m a b →
          E m (Function.update f (y i) r ∘ a) (Function.update f (y i) r ∘ b)) :
    E n (Function.update x i r) y := by
  classical
  have last (s) (a : i < s) (k : s ≤ n) : s = n :=
    k.eq_or_lt.resolve_right fun m =>
      w.2 (e.shape.right _ _ a k) (e.shape.right _ _ m le_rfl)
  refine unfold_E.mpr ⟨⟨?_,e.shape.right,?_⟩,?_⟩
  · intro s t k v
    by_cases a : s = i
    · subst s
      rw [Function.update_self,Function.update_of_ne k.ne',last _ k v]
      exact b
    rw [Function.update_of_ne a]
    by_cases z : t = i
    · subst t
      rw [Function.update_self]
      exact L _ k
    rw [Function.update_of_ne z]
    exact e.shape.left _ _ k v
  · intro s k
    by_cases z : s = i
    · subst s
      rw [Function.update_self]
      exact u
    rw [Function.update_of_ne z]
    exact e.shape.le _ k
  intro F low
  obtain ⟨f,P,K,W⟩ := H F low
  refine ⟨Function.update f (y i) r,?_,?_,?_,?_,W⟩
  · intro z m a k l
    have B := l.trans_le (w.le_of_lt (low _ k))
    rw [Function.update_of_ne B.ne]
    rcases (w.le_of_lt (low _ k)).eq_or_lt with rfl|v
    · rw [Function.update_self]
      exact K _ m B
    rw [Function.update_of_ne v.ne]
    exact P.mono _ m _ k l
  · intro z m l
    rw [Function.update_of_ne h.ne] at l
    rw [Function.update_of_ne (l.trans ((e.shape.le _ (Nat.zero_le _)).trans_lt
      (e.shape.right _ _ h j.le))).ne]
    exact P.fix _ m l
  · intro s k m
    have t := k.lt_of_ne fun z => lt_irrefl _ ((low _ m).trans_eq (congrArg y z.symm))
    rcases lt_trichotomy s i with v|rfl|v
    · rw [Function.update_of_ne (e.shape.right _ _ v j.le).ne,Function.update_of_ne v.ne]
      exact P.pin _ k m
    · simp
    exact (t.ne (last _ v k)).elim
  intro z m
  rw [Function.update_of_ne j.ne']
  rcases (w.le_of_lt (low _ m)).eq_or_lt with rfl|v
  · rw [Function.update_self]
    exact b
  rw [Function.update_of_ne v.ne]
  exact P.bound _ m

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.replace_immediate
