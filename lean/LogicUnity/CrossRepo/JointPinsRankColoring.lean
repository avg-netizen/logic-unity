import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# A coloring of countable sequences

When countable sequences suffice to code arbitrary subsets, assign
each injection and each desired color a fresh sequence from its
range. No coloring theorem for arbitrary infinite cardinals is
needed.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

universe u

namespace Hierarchy

namespace Coloring

open Cardinal

variable {A B C : Type u}

/-- Each request has a full copy of the candidate space to choose
from. Process the requests in the initial well-order. -/
theorem representatives (k : #A ≤ #B) (R : A → (B ↪ C)) :
    ∃ g : A → B, Function.Injective (fun a => R a (g a)) := by
  classical
  obtain ⟨ord,w,h⟩ := Cardinal.exists_ord_eq_type_lt A
  have e (a : A) (v : ∀ b : A, b < a → B) :
      ∃ t : B, ∀ b (l : b < a), R a t ≠ R b (v b l) := by
    let f := fun b : Set.Iio a => R b.val (v _ b.prop)
    by_contra! q
    have s : Set.range (R a) ⊆ Set.range f := by
      rintro _ ⟨t,rfl⟩
      obtain ⟨b,l,u⟩ := q t
      exact ⟨⟨b,l⟩,u.symm⟩
    have m : #B ≤ #(Set.Iio a) :=
      by
        have l := (Cardinal.mk_le_mk_of_subset s).trans (Cardinal.mk_range_le (f:=f))
        exact (Cardinal.mk_congr (Equiv.ofInjective _ (R a).injective)).le.trans l
    exact (Cardinal.mk_Iio_lt a h).not_ge (k.trans m)
  let p := fun a v => (e a v).choose
  let g : A → B := wellFounded_lt.fix p
  have z (a b : A) (l : b < a) : R a (g a) ≠ R b (g b) := by
    have r : g a = p a (fun b _ => g b) := WellFounded.fix_eq _ _ _
    rw [r]
    exact (e a (fun b _ => g b)).choose_spec b l
  refine ⟨g,fun a b t => ?_⟩
  rcases lt_trichotomy a b with m|m|m
  · exact (z b a m t.symm).elim
  · exact m
  exact (z a b m t).elim

variable (A : Type u) [Infinite A]

theorem request_size : #((A ↪ A) × A) = #(Set A) := by
  have i := Cardinal.aleph0_le_mk A
  rw [Cardinal.mk_prod,Cardinal.mk_embedding_eq_arrow_of_le le_rfl,
    ←Cardinal.power_def,Cardinal.power_self_eq i,Cardinal.mk_set]
  simp only [Cardinal.lift_id]
  exact Cardinal.mul_eq_left (i.trans (Cardinal.cantor _).le)
    (Cardinal.cantor _).le (Cardinal.mk_ne_zero _)

def Universal (c : (ℕ → A) → A) : Prop :=
  ∀ (f : A ↪ A) (y : A), ∃ x : ℕ → A, c (f ∘ x) = y

theorem coloring (k : #(Set A) ≤ #(ℕ → A)) : ∃ c : (ℕ → A) → A, Universal A c := by
  classical
  let R : ((A ↪ A) × A) → ((ℕ → A) ↪ (ℕ → A)) :=
    fun p => ⟨fun x => p.1 ∘ x,fun _ _ t => funext fun n => p.1.injective (congrFun t n)⟩
  obtain ⟨g,z⟩ := representatives ((request_size A).le.trans k) R
  let d := fun p => R p (g p)
  refine ⟨Function.extend d Prod.snd (fun _ => Classical.arbitrary A),fun f y => ?_⟩
  exact ⟨g (f,y),z.extend_apply Prod.snd _ (f,y)⟩

end Coloring

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Coloring.representatives
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Coloring.request_size
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Coloring.coloring
