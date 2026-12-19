import LogicUnity.CrossRepo.RealizeFirstFunctor

/-!
# Exact elementarity boundary for fixed-point reindexing

An unshifted extension is elementary exactly when it fixes index zero.
A leading gap already contradicts the pullback of the least singleton.
One outer application of the seed dilator gives a faithful elementary
action of all shifts, with critical points at the successor marks.
-/

namespace LogicUnity.CrossRepo.RealizeFirstAction
open MixedIter SubtleOmega FactLogic Filter ImageMover
open RnDilatorIteratedCollapse
variable {Ω : Type} [LinearOrder Ω] (U : NormalMeasure Ω)

local notation "X" => First U
local notation "D" => uniform U (First U)
local notation "e" => firstRoll U
variable [WellFoundedLT Ω]

theorem leading_gap {f : Shift} (h : 0 < f 0) : least U < extend U f (least U) :=
  (extend_first U (k:=0) (f:=f) (by simp) h).2

theorem not_mover {f : Shift} (h : 0 < f 0) (k : X) : ¬ MoverI (extend U f) k := by
  classical
  intro v
  obtain ⟨r,_,_,b,_⟩ := v.back (least U) {least U} (by
    intro x a
    rw [Finset.mem_singleton] at a
    exact a.symm ▸ leading_gap U h)
  exact (least_le U _).not_gt (b _ (Finset.mem_singleton_self _))

theorem elementary_iff (f : Shift) : Elementary (extend U f) ↔ f 0 = 0 := by
  refine ⟨fun h => ?_,elementary_zero U f⟩
  by_contra d
  have p := Nat.pos_of_ne_zero d
  exact not_mover U p _ (h.mover (fun x a => ((least_le U x).not_gt a).elim) (leading_gap U p))

noncomputable def act (f : Shift) := lift U (extend U f)

theorem act_el (f : Shift) : Elementary (act U f) := elementary_lift U _

theorem act_mark (f : Shift) (n : ℕ) :
    act U f (mark U (n+1)) = mark U (f n+1) := by
  rw [act,mark_next,mark_next,lift_next,extend_mark]

theorem act_id (x : X) : act U (RelEmbedding.refl _) x = x :=
  (lift_fixed _ _ _).mpr fun _ _ => extend_id _ _

theorem act_comp (f g : Shift) (x : X) :
    act U (f.trans g) x = act U g (act U f x) := by
  have t : extend U (f.trans g) = (extend U f).trans (extend U g) :=
    DFunLike.ext _ _ (extend_comp _ _ _)
  rw [act,t,lift_product]
  rfl

theorem act_inj : Function.Injective (act U) := by
  intro f g h
  ext i
  have a := DFunLike.congr_fun h (mark U (i+1))
  rw [act_mark,act_mark] at a
  exact Nat.succ.inj ((mark_mono U).injective a)

theorem act_mover {f : Shift} {k : ℕ} (low : ∀ i < k, f i = i) (high : k < f k) :
    MoverI (act U f) (mark U (k+1)) := by
  rw [mark_next]
  have p := extend_first U low high
  exact mover_lift U _ p.1 p.2

theorem act_prefix (f g : Shift) (n : ℕ) :
    (∀ x < mark U (n+1), act U f x = act U g x) ↔ ∀ i < n, f i = g i := by
  constructor
  · intro h i l
    have a := h _ (mark_mono U (Nat.succ_lt_succ l))
    rw [act_mark,act_mark] at a
    exact Nat.succ.inj ((mark_mono U).injective a)
  · intro h x l
    rw [mark_next,below] at l
    exact (lift_agree U _ _ x).mpr fun y b => finite_read U n h (l y b)

theorem act_crit_iff (f : Shift) (k : ℕ) :
    MoverI (act U f) (mark U (k+1)) ↔ (∀ i < k, f i = i) ∧ k < f k := by
  refine ⟨fun t => ⟨?_,?_⟩,fun h => act_mover _ h.1 h.2⟩
  · intro i b
    have a := t.fix _ (mark_mono U (Nat.succ_lt_succ b))
    rw [act_mark] at a
    exact Nat.succ.inj ((mark_mono U).injective a)
  · have a := t.moves
    rw [act_mark] at a
    exact Nat.lt_of_succ_lt_succ ((mark_mono U).lt_iff_lt.mp a)

end LogicUnity.CrossRepo.RealizeFirstAction

#print axioms LogicUnity.CrossRepo.RealizeFirstAction.not_mover
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.elementary_iff
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.act_el
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.act_comp
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.act_inj
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.act_prefix
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.act_crit_iff
