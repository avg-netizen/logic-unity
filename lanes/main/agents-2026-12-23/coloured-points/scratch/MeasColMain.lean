import MeasColRec

/-!
# Order, limits and points in the iterates of one measure: the results

`lim_rule`: one computable rule for names for all good I. `lim_closed`: if M_I is well-founded, the points of least copies are
κ_j + ω·a + b (for the names before the first point: ω·a + b, or the number b − 1). `good_least`, `good_omega`: which I are good.
`coloured_points`: the five parts together.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal
open Rel MainBench

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-- A good order that is not empty has a least element. So ℤ, ℚ and ω* are not good. -/
theorem good_least {I : Type u} [LinearOrder I] (g : MainBench.Good I) [Nonempty I] : ∃ i : I, ∀ j, i ≤ j := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨m, hm⟩ := g 0 ⟨fun _ => i, fun a b l => absurd l (by omega)⟩
  refine ⟨m, fun j => not_lt.mp fun l => ?_⟩
  have := (Set.ncard_eq_zero hm.1).mp hm.2
  exact (this ▸ (show j ∈ Iio m from l) : j ∈ (∅ : Set I))

/-- ω followed by any linear order is good. So good orders need not be well-ordered. -/
theorem good_omega (J : Type u) [LinearOrder J] : MainBench.Good (ULift.{u} ℕ ⊕ₗ J) := by
  intro j _
  have im : Iio (toLex (.inl ⟨j⟩) : ULift.{u} ℕ ⊕ₗ J) = (fun n : ℕ => (toLex (.inl ⟨n⟩) : ULift.{u} ℕ ⊕ₗ J)) '' (Finset.range j : Set ℕ) := by
    ext x
    rcases h : ofLex x with n | y
    · obtain rfl : x = toLex (.inl n) := h
      obtain ⟨n⟩ := n
      refine (show (toLex (.inl ⟨n⟩) : ULift.{u} ℕ ⊕ₗ J) < toLex (.inl ⟨j⟩) ↔ _ from Sum.Lex.inl_lt_inl_iff).trans ?_
      constructor
      · exact fun l => ⟨n, by simpa using l, rfl⟩
      · rintro ⟨m, hm, e⟩
        have : m = n := congrArg ULift.down (Sum.inl_injective e)
        subst this; simpa using hm
    · obtain rfl : x = toLex (.inr y) := h
      refine iff_of_false (fun l => Sum.Lex.not_inr_lt_inl l) ?_
      rintro ⟨m, -, e⟩; exact absurd e (by intro k; cases k)
  have inj : Function.Injective fun n : ℕ => (toLex (.inl ⟨n⟩) : ULift.{u} ℕ ⊕ₗ J) := fun a b e => congrArg ULift.down (Sum.inl_injective e)
  refine ⟨toLex (.inl ⟨j⟩), by rw [im]; exact (Finset.finite_toSet _).image _, ?_⟩
  rw [im, Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset, Finset.card_range]

section Iterates
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- **One computable rule for names for all good I**: names (j, a, b), step `stepT`, order `leT`. -/
theorem lim_rule (I : Type u) [LinearOrder I] (g : MainBench.Good I) :
    IsRule (limW hE H I) stepT leT (fun s => Has I s.1) (valT (ksc hE H) (knl hE H) (kpt hE H (I := I))) (0, 0, 0) :=
  ⟨stepT_comp, leT_comp, lim_greedy hE H g, has_zero, rfl, fun a b ha hb => grid_le (ki_grid hE H) (kpt_mono hE H) (fun _ => Iff.rfl) g a b ha hb⟩

open Classical in
/-- The position of point number j, 0 if there is none. -/
noncomputable def ptPos (I : Type u) [LinearOrder I] [WellFoundedLT (KI hE H I)] (j : ℕ) : Ordinal.{u+1} :=
  if h : ∃ i : I, Nth j i then pos (kpt hE H h.choose) else 0

/-- **Names in closed form in M_I**: every point of every least copy is κ_j + ω·a + b, with j, a, b computed from the word. -/
theorem lim_closed (I : Ix.{u}) (g : MainBench.Good I.I) [WellFoundedLT (KI hE H I.I)] (p : List (Bool × Bool)) (h : (limLevel hE H).Occurs p I) :
    ∃ e : Fin p.length → KI hE H I.I, (limLevel hE H).LeastCopy p I e ∧
      ∀ i : Fin p.length, ∃ s, run stepT (0, 0, 0) (p.take (i.val+1)) = some s ∧ pos (e i) = clo (ptPos hE H I.I) s := by
  obtain ⟨e, he, k⟩ := lim_value hE H I g p h
  refine ⟨e, he, fun i => ?_⟩
  obtain ⟨s, h1, h2, h3⟩ := k i
  refine ⟨s, h1, val_typein (ki_grid hE H) g (fun j i hi => ?_) s h2 h3⟩
  have ex : ∃ i : I.I, Nth j i := ⟨i, hi⟩
  rw [ptPos, dif_pos ex, ex.choose_spec.unique hi]

/-- **The five parts.** -/
theorem coloured_points :
    (Computable occT ∧ ∀ (I : Ix.{u}) p, occT (numIx I.I, p) = true ↔ (limLevel hE H).Occurs p I) ∧
    (∀ I : Ix.{u}, ((limLevel hE H).Least I ↔ MainBench.Good I.I) ∧ ((limLevel hE H).Compare I ↔ MainBench.Good I.I) ∧ ((limLevel hE H).Agree I I ↔ MainBench.Good I.I)) ∧
    (Computable limT ∧ ∀ I : Ix.{u}, MainBench.Good I.I → (limLevel hE H).Tests limT I) ∧
    (∀ I J : Ix.{u}, MainBench.Good I.I → MainBench.Good J.I → (limLevel hE H).Agree I J) ∧
    ∀ I J : Ix.{u}, (limLevel hE H).Recover I J ↔ ¬ ∃ σ : I.I → J.I, StrictMono σ :=
  ⟨lim_occ_prog hE H, fun I => ⟨lim_least hE H I, lim_compare hE H I, lim_agree_self hE H I⟩, ⟨limT_comp, lim_tests hE H⟩, lim_agree hE H, lim_recover hE H⟩

end Iterates
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.lim_closed
#print axioms LogicUnity.CrossRepo.MainCoitPart.coloured_points
#print axioms LogicUnity.CrossRepo.MainCoitPart.lim_rule
#print axioms LogicUnity.CrossRepo.MainCoitPart.good_omega
#print axioms LogicUnity.CrossRepo.MainCoitPart.good_least
