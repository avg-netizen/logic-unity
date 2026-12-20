import LogicUnity.CrossRepo.JointPinsClosureMoveToRigid

/-!
# Raising a last proper source along reach

At an input immediately before the roof the reset can be reversed.
At a noninitial pin this needs no rigidity, finiteness or movement assumption.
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

theorem raise_last (e : E n x y) (pos : 0 < i) (j : i < n) (w : y i ⋖ y n)
    (R : Reach (x i) a) (g : a < x n) (s : a ≤ y i) :
    E n (Function.update x i a) y := by
  classical
  have k : x i ≤ a := R.shape.le 0 le_rfl
  refine unfold_E.mpr ⟨⟨?_,e.shape.right,?_⟩,?_⟩
  · intro u v l h
    by_cases m : u = i
    · subst u
      have V := h.eq_or_lt.resolve_right fun b =>
        w.2 (e.shape.right _ _ l h) (e.shape.right _ _ b le_rfl)
      rw [V,Function.update_self,Function.update_of_ne j.ne']
      exact g
    rw [Function.update_of_ne m]
    by_cases d : v = i
    · subst v
      rw [Function.update_self]
      exact (e.shape.left _ _ l h).trans_le k
    rw [Function.update_of_ne d]
    exact e.shape.left _ _ l h
  · intro u h
    by_cases m : u = i
    · rw [m,Function.update_self]
      exact s
    rw [Function.update_of_ne m]
    exact e.shape.le _ h
  intro F low
  let B := insert (y i) F
  have I : y i ∈ B := Finset.mem_insert_self _ _
  have Y : F ⊆ B := Finset.subset_insert _ _
  obtain ⟨f,H⟩ := e.respond B (by
    intro z h
    exact (Finset.mem_insert.mp h).elim (fun t => t.trans_lt w.lt) (low _))
  have J := H.pin _ j.le I
  have r (z) (m : z ∈ F) := w.le_of_lt (low _ m)
  have K : OrderOn F f := fun _ a _ b => H.mono _ (Y a) _ (Y b)
  refine ⟨Function.update f (y i) a,K.top r (J.le.trans k),?_,?_,?_,?_⟩
  · intro z m v
    rw [Function.update_of_ne pos.ne] at v
    have l := v.trans_le ((e.shape.le _ (Nat.zero_le _)).trans
      (e.shape.right _ _ pos j.le).le)
    exact (Function.update_of_ne l.ne _ _).trans (H.fix _ (Y m) v)
  · intro z h m
    by_cases d : z = i
    · simp [d]
    have u := last_index e.shape j w h (low _ m) d
    rw [Function.update_of_ne (e.shape.right _ _ u j.le).ne,Function.update_of_ne d]
    exact H.pin _ h (Y m)
  · intro z m
    rw [Function.update_of_ne j.ne']
    rcases (r _ m).eq_or_lt with h|h
    · rw [h,Function.update_self]
      exact g
    rw [Function.update_of_ne h.ne]
    exact H.bound _ (Y m)
  intro u X Y' d e'
  have V : Reach (f (y i)) a := by rwa [J]
  exact (top_iff K r e' V).mpr (H.keep _ _ _ d
    (fun _ b => ⟨Y (e' _ b).1,Y (e' _ b).2⟩))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.raise_last
