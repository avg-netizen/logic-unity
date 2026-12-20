import LogicUnity.CrossRepo.JointPinsClosureLevelPair

/-!
# Responses fixing a distinguished successor

This single-point version only needs rigidity at the distinguished
point, triviality of its terminal rows, and the ability to fix its
predecessor on rows carrying the distinguished point.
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


variable {F : Finset Ω} {f : Ω → Ω} {i : ℕ} {r : Ω}

structure SinglePoint (q p : Ω) : Prop where
  next : q ⋖ p
  rigid : ∀ n (x y : ℕ → Ω), E n x y → ∀ i ≤ n, x i = p ↔ y i = p
  terminal : ∀ n (x y : ℕ → Ω), E n x y → y n = p → ∀ i ≤ n, x i = y i
  fix : ∀ n (x y : ℕ → Ω), E n x y → ∀ i < n, y i = p →
    ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, Response n x y E E F f ∧ f q = q

def OneReset (q p a : Ω) := ∀ r F f, PosCopy a r F f → q ∈ F → p ∈ F → f q = q →
  PosCopy a r F (Function.update f p p)

theorem SinglePoint.response (D : SinglePoint q p) (e : E n x y)
    (j : i < n) (X : x i = q) (Y : y i = q) (g : p < y n)
    (J : OneReset q p (x n)) (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ f p = p := by
  classical
  let B := insert q (insert p F)
  have Q : q ∈ B := by simp [B]
  have P : p ∈ B := by simp [B]
  have I : F ⊆ B := fun _ m => by simp [B,m]
  obtain ⟨f,H⟩ := e.respond B (by
    intro z m
    simp only [B,Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    exacts [D.next.lt.trans g,g,low _ m])
  have K := H.pin _ j.le (show y i ∈ B from Y.symm ▸ Q)
  rw [Y,X] at K
  have W := (J (x 0) _ f ⟨H.mono,H.fix,H.bound,H.keep⟩ Q P K).restrict I
  refine ⟨_,⟨W.mono,W.fix,?_,W.bound,W.keep⟩,Function.update_self ..⟩
  intro z h m
  by_cases d : y z = p
  · rw [d,(D.rigid _ _ _ e _ h).mpr d,Function.update_self]
  exact (Function.update_of_ne d _ _).trans (H.pin _ h (I m))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.SinglePoint.response
