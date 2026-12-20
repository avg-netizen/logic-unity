import LogicUnity.CrossRepo.JointPinsClosureActiveMoving

/-!
# Restoring an active output that arrives from outside

The finite floor forces an immediate roof before and after carrying
the lowered row through the copy. Tightening that last roof accounts
for a possible active terminal output as well.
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

theorem ActiveCopy.outgoing (B : ActiveCopy (o) q p d c r F f)
    (D : OpenSlide (o) q p a) (e : E n x y) (M : On F n x y)
    (j : i < n) (X : ActivePin (o) q (x i)) (Y : ¬ActivePin (o) q (y i)) :
    E n (activeReset (o) q f ∘ x) (activeReset (o) q f ∘ y) := by
  let g := activeReset (o) q f
  have k := (e.shape.le _ j.le).lt_of_ne fun h => Y (h ▸ X)
  have R := D.floor hreg
  obtain ⟨w,_,_,G⟩ := R.moving hreg X.1 e j k
  have J (t) (h : t ≤ n) : g (y t) = f (y t) := by
    refine active_out ?_
    intro U
    rcases h.eq_or_lt with rfl|h
    · exact Y (U.lower (X.1.le.trans k.le) w.le)
    by_cases v : t = i
    · exact Y (v ▸ U)
    exact (G _ (last_index e.shape j w h.le (e.shape.right _ _ h le_rfl) v)).not_ge
      (R.pass hreg e h U.1).le
  have E' := R.lower hreg X.1 e j k
  have K := B.copy.keep _ _ _ E' (support_lower M B.root)
  have A : (f ∘ Function.update x i q) i = q := by simp [B.fixed]
  have l := X.1.le.trans_lt k
  have U := A.trans_lt (B.fixed.ge.trans_lt (B.copy.mono _ B.root _ (M _ j.le).2 l))
  have P : FiniteLayer q ((f ∘ Function.update x i q) i) := A.symm ▸ FiniteLayer.base q
  have W := (R.moving hreg P K j U).1
  have S' := image_shape e.shape (active_order (o) B.toRootMap) M
  have V : g (y i) ⋖ g (y n) := by rwa [J _ j.le,J _ le_rfl]
  refine D.restore_pin hreg e j k X ?_ V S'
  have H := tighten_last K j W (a:=g (x n))
    (A.trans_lt (X.1.le.trans_lt ((active_in X).symm.trans_lt (S'.left _ _ j le_rfl))))
    ((S'.le _ le_rfl).trans_eq (J _ le_rfl))
  refine H.congr ?_ (fun _ h => (J _ h).symm)
  intro t h
  rcases h.eq_or_lt with rfl|h
  · rw [Function.update_self,Function.comp_apply,Function.update_of_ne j.ne']
  rw [Function.update_of_ne h.ne]
  by_cases s : t = i
  · subst t
    rw [A,Function.comp_apply,Function.update_self]
    exact (active_in (ActivePin.root (o) q)).symm
  have Z := G _ (last_index e.shape j w h.le (e.shape.right _ _ h le_rfl) s)
  rw [Function.comp_apply,Function.comp_apply,Function.update_of_ne s]
  exact (active_before (o) Z).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ActiveCopy.outgoing
