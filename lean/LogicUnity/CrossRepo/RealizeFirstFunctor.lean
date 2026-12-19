import LogicUnity.CrossRepo.RealizeFirstApprox

/-!
# A faithful action of all increasing slot maps inside the fixed point

The chosen marks realize the prescribed action exactly. Each application
of the seed map consumes one slot. The extension is functorial, and a
shift fixing the first slot is elementary for the image language.
-/

namespace LogicUnity.CrossRepo.RealizeFirstAction
open MixedIter SubtleOmega FactLogic Filter ImageMover
open RnDilatorIteratedCollapse
variable {Ω : Type} [LinearOrder Ω] (U : NormalMeasure Ω)

local notation "X" => First U
local notation "D" => uniform U (First U)
local notation "e" => firstRoll U
variable [WellFoundedLT Ω]

theorem along (f : Shift) (k : ℕ) (x : X) :
    extend U f ((next U)^[k] x) =
      (next U)^[f k] (lift U (extend U (beyond f k)) x) := by
  induction k generalizing f with
  | zero => exact extend_eq U f x
  | succ k ih =>
    rw [Function.iterate_succ_apply',extend_eq U f,lift_next,
        ←Function.iterate_succ_apply,ih (tail f),beyond_tail,
        ←Function.iterate_add_apply,tail_value]

theorem extend_mark (f : Shift) (k : ℕ) : extend U f (mark U k) = mark U (f k) := by
  rw [mark,along,lift_least]
  rfl

theorem faithful : Function.Injective (extend U) := by
  intro f g h
  ext i
  apply (mark_mono U).injective
  rw [←extend_mark,←extend_mark,h]

theorem extend_comp (f g : Shift) (x : X) :
    extend U (f.trans g) x = extend U g (extend U f x) := by
  have w : WellFounded (fun a b : X => a < b) := wellFounded_lt
  induction x using w.induction generalizing f g with
  | h x ih =>
    rw [extend_eq U (f.trans g),extend_eq U f,along,tail_trans,RelEmbedding.trans_apply,←lift_product]
    apply congrArg
    apply (lift_agree U _ _ x).mpr
    exact fun z hz => ih z (descending U _ z hz) _ _

theorem extend_id (x : X) : extend U (RelEmbedding.refl _) x = x := by
  let f : Shift := RelEmbedding.refl _
  have h : f.trans f = f := by ext; rfl
  have a := extend_comp U f f x
  rw [h] at a
  exact (extend U f).injective a.symm

theorem extend_first {f : Shift} {k : ℕ} (low : ∀ i < k, f i = i) (high : k < f k) :
    (∀ x < mark U k, extend U f x = x) ∧ mark U k < extend U f (mark U k) := by
  refine ⟨fun x h => ?_,?_⟩
  · exact (finite_read U k (f:=f) (g:=RelEmbedding.refl _) low h).trans (extend_id U _)
  · rw [extend_mark]
    exact mark_mono U high

theorem if_zero (f : Shift) (h : f 0 = 0) : extend U f = lift U (extend U (tail f)) := by
  ext x
  rw [extend_eq U f,h]
  rfl

theorem elementary_zero (f : Shift) (h : f 0 = 0) : Elementary (extend U f) := by
  rw [if_zero U f h]
  exact elementary_lift U _

theorem unique (F : Shift → X ↪o X)
    (h : ∀ f x, F f x = (next U)^[f 0] (lift U (F (tail f)) x)) : F = extend U := by
  have w : WellFounded (fun a b : X => a < b) := wellFounded_lt
  funext f
  ext x
  induction x using w.induction generalizing f with
  | h x ih =>
    rw [h f x,extend_eq]
    exact congrArg _ ((lift_agree U _ _ _).mpr fun z hz => ih z (descending U x z hz) _)

theorem prefix_iff (f g : Shift) (n : ℕ) :
    (∀ x < mark U n, extend U f x = extend U g x) ↔ ∀ i < n, f i = g i := by
  refine ⟨fun a i l => ?_,fun a _ b => finite_read U n a b⟩
  have v := a _ (mark_mono U l)
  rw [extend_mark,extend_mark] at v
  exact (mark_mono U).injective v

end LogicUnity.CrossRepo.RealizeFirstAction

#print axioms LogicUnity.CrossRepo.RealizeFirstAction.along
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.extend_mark
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.faithful
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.extend_comp
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.extend_id
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.extend_first
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.elementary_zero
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.unique
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.prefix_iff
