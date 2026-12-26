-- Origin: logic-lineages, module Proofs.N61.Minima; 61 of 81 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N27.Presents
import Proofs.N61.Reflection

/-! # Minima

10 of the 10 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`pattern_index_le`, `canonicalValue`, `canonicalValue_spec`, `canonicalValue_eq`.
-/

namespace Proofs.N61

open Classical Ordinal OriginalProblems.Patterns Proofs.N27

noncomputable def reflectingChain (R : Rows) (A : ℕ → Prop) (additive : Bool) : ℕ → Ord
  | 0 => reflectAbove R A additive 0
  | i+1 => reflectAbove R A additive (reflectingChain R A additive i)

theorem reflectingChain_mono (R : Rows) (A : ℕ → Prop) (additive : Bool) :
    StrictMono (reflectingChain R A additive) :=
  strictMono_nat_of_lt_succ (fun _ => lt_reflectAbove R A additive _)

theorem reflectingChain_closed (R : Rows) (A : ℕ → Prop) (additive : Bool) :
    ∀ i, WitnessClosed R A additive (reflectingChain R A additive i)
  | 0 => reflectAbove_closed R A additive 0
  | i+1 => reflectAbove_closed R A additive (reflectingChain R A additive i)

theorem pattern_index_le {n c i j : ℕ} (hc : pattern n c) (hi : i < size c) (hj : j < size c) :
    ∀ k ≤ n, rel c k i j → i ≤ j
  | 0, _, h => by simpa [rel] using h
  | k+1, hk, h =>
    pattern_index_le hc hi hj k ((Nat.le_succ _).trans hk)
      ((hc.2 k (lt_of_lt_of_le (Nat.lt_succ_self _) hk) i hi j hj i hi).2.1 h)

/-- Any presenting system has covers of all finite positive diagrams in its
available rows. The embedding comes from a simultaneous full reflection chain. -/
theorem cover_exists {R : Rows} {A : ℕ → Prop} {additive : Bool} (hR : presents A additive R)
    {n c : ℕ} (hA : ∀ k ≤ n, 0 < k → A k) (hc : pattern n c) :
    ∃ f : Fin (size c) → Ord, covers R n c f := by
  let f (i : Fin (size c)) := reflectingChain R A additive i.val
  let hm := reflectingChain_mono R A additive
  refine ⟨f,fun _ _ h => hm h,fun k hk i j h => ?_⟩
  have hIJ : i.val ≤ j.val := pattern_index_le hc i.isLt j.isLt k hk h
  have hf : f i ≤ f j := hm.monotone hIJ
  rcases k with (_ | k)
  · exact (hR.1 _ _).mpr hf
  · exact presenting_row_of_closed hR hf (reflectingChain_closed R A additive i.val)
      (reflectingChain_closed R A additive j.val) (Nat.zero_lt_succ _) (hA _ hk (Nat.zero_lt_succ _))

theorem attainable_max_nonempty {R : Rows} {A : ℕ → Prop} {additive : Bool}
    (hR : presents A additive R) {n c : ℕ} (hA : ∀ k ≤ n, 0 < k → A k)
    (hc : pattern n c) :
    ({β | ∃ f : Fin (size c) → Ord, covers R n c f ∧ IsGreatest (Set.range f) β} : Set Ord).Nonempty := by
  obtain ⟨f,hf⟩ := cover_exists hR hA hc
  let i : Fin (size c) := ⟨size c - 1, by have h := hc.1; omega⟩
  refine ⟨f i,f,hf,⟨⟨i,rfl⟩,?_⟩⟩
  rintro y ⟨j,rfl⟩
  apply hf.1.monotone
  change j.val ≤ size c-1
  have h := j.isLt
  omega

theorem value_exists_unique {R : Rows} {A : ℕ → Prop} {additive : Bool}
    (hR : presents A additive R) {n c : ℕ} (hA : ∀ k ≤ n, 0 < k → A k)
    (hc : pattern n c) : ∃! α, valueIs R n c α := by
  let B : Set Ord := {β | ∃ f : Fin (size c) → Ord, covers R n c f ∧ IsGreatest (Set.range f) β}
  obtain ⟨β,hβ,hm⟩ := wellFounded_lt.has_min B (attainable_max_nonempty hR hA hc)
  have hb : IsLeast B β := ⟨hβ,fun x hx => not_lt.mp (hm x hx)⟩
  exact ⟨β,hb,fun a ha => le_antisymm (ha.2 hb.1) (hb.2 ha.1)⟩

noncomputable def canonicalValue (n c : ℕ) : Ord :=
  if hc : pattern n c then (value_exists_unique (presents_canon (fun _ => True) false)
    (fun _ _ _ => trivial) hc).exists.choose else 0

theorem canonicalValue_spec {n c : ℕ} (hc : pattern n c) :
    valueIs (canon (fun _ => True) false) n c (canonicalValue n c) := by
  unfold canonicalValue
  rw [dif_pos hc]
  exact (value_exists_unique (presents_canon (fun _ => True) false) (fun _ _ _ => trivial) hc).exists.choose_spec

theorem canonicalValue_eq {n c : ℕ} (hc : pattern n c) {a : Ord}
    (ha : valueIs (canon (fun _ => True) false) n c a) : a = canonicalValue n c := by
  have hh := canonicalValue_spec hc
  exact le_antisymm (ha.2 hh.1) (hh.2 ha.1)

end Proofs.N61
