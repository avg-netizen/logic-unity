import LogicUnity.CrossRepo.JointPinsClosureSinglePoint

/-!
# Substituting an anchor for one distinguished pair

If the predecessor is already present it is a fixed pair. Otherwise
the available responses allow the distinguished pair to be changed
to its predecessor. In either case the resulting row has a fixed
anchor to which the smaller reset law applies.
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

theorem SinglePoint.anchor (D : SinglePoint q p) (e : E n x y)
    (j : i < n) (k : x i = p) (l : y i = p) :
    ∃ d, (d = q ∨ d = p) ∧ E n (Function.update x i d) (Function.update y i d) ∧
      ∃ t < n, Function.update x i d t = q ∧ Function.update y i d t = q := by
  classical
  have g := l.symm.trans_lt (e.shape.right _ _ j le_rfl)
  by_cases H : ∃ t < i, y t = q
  · obtain ⟨t,h,a⟩ := H
    obtain ⟨f,V,Z⟩ := D.fix _ _ _ e _ j l {q} (by simpa using D.next.lt.trans g)
    have b := (V.pin _ (h.le.trans j.le) (by simp [a])).symm.trans ((congrArg _ a).trans Z)
    have U : Function.update x i p = x := k ▸ Function.update_eq_self ..
    have W : Function.update y i p = y := l ▸ Function.update_eq_self ..
    exact ⟨p,.inr rfl,by rwa [U,W],t,h.trans j,by rwa [U],by rwa [W]⟩
  have L (t) (h : t < i) := (D.next.le_of_lt
    ((e.shape.right _ _ h j.le).trans_eq l)).lt_of_ne fun v => H ⟨_,h,v⟩
  refine ⟨q,.inl rfl,?_,i,j,Function.update_self ..,Function.update_self ..⟩
  refine unfold_E.mpr ⟨⟨update_inc e.shape.left (D.next.le.trans_eq k.symm)
    (fun _ h => (e.shape.le _ (h.le.trans j.le)).trans_lt (L _ h)),
    update_inc e.shape.right (D.next.le.trans_eq l.symm) L,?_⟩,?_⟩
  · intro r h
    by_cases u : r = i
    · simp [u]
    rw [Function.update_of_ne u,Function.update_of_ne u]
    exact e.shape.le _ h
  intro F low
  rw [Function.update_of_ne j.ne'] at low
  obtain ⟨f,V,Z⟩ := D.fix _ _ _ e _ j l F low
  refine ⟨f,V.mono,?_,?_,?_,V.keep⟩
  · intro z m h
    by_cases u : 0 = i
    · subst i
      rw [Function.update_self] at h
      exact V.fix _ m (h.trans_le (D.next.le.trans_eq k.symm))
    rw [Function.update_of_ne u] at h
    exact V.fix _ m h
  · intro t h m
    by_cases u : t = i
    · subst t; simpa using Z
    rw [Function.update_of_ne u] at m ⊢
    rw [Function.update_of_ne u]
    exact V.pin _ h m
  rw [Function.update_of_ne j.ne']
  exact V.bound

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.SinglePoint.anchor
