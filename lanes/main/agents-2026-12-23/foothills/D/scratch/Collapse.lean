import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Order.WellFounded
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-! # Counts for an order with a gap: one collapse

X is the part of a generated order below a gap, T the part above it (terms). `th : T → X` takes a term below the gap,
`supp t` are the points of X that occur in t. X need not contain T, and T is not an initial segment of anything.

* `Collapse.wellFounded`: four laws give the well-order of X from the well-order of the terms over the accessible part.
* `no_below`, `no_law`, `no_gen`, `no_terms`: none of the laws can be left out.
* `Collapse.initial`: pieces of T that are initial give initial segments of X (condensation).
* `Collapse.type_le`: so X can be counted by the pieces, whatever happens above the gap. -/

namespace Foothills

universe u v
open Ordinal

/-- The data of a collapse. -/
structure Data (X : Type u) (T : Type v) where
  lt : T → T → Prop
  th : T → X
  supp : T → Set X

variable {X : Type u} {T : Type v} [LinearOrder X] (C : Data X T)

namespace Data
/-- What occurs in a term is below its value. -/
def Below : Prop := ∀ s, ∀ x ∈ C.supp s, x < C.th s
/-- A smaller value comes from a smaller term, or lies under a point that occurs. -/
def Law : Prop := ∀ s t, C.th t < C.th s → C.lt t s ∨ ∃ x ∈ C.supp s, C.th t ≤ x
/-- x occurs in a term with value y. -/
def Occ (x y : X) : Prop := ∃ t, C.th t = y ∧ x ∈ C.supp t
/-- Each point is generated. -/
def Gen : Prop := (∀ x, ∃ t, C.th t = x) ∧ WellFounded C.Occ
/-- The accessible part of X. -/
def W (X : Type u) [LinearOrder X] : Set X := {x | Acc (· < ·) x}
/-- The terms over a set of points. -/
def Over (A : Set X) : Set T := {t | C.supp t ⊆ A}
/-- The terms over the accessible part are well-founded. -/
def Terms : Prop := WellFounded fun s t : C.Over (W X) => C.lt s t

/-- **One collapse.** -/
theorem wellFounded (hb : C.Below) (hl : C.Law) (hg : C.Gen) (ht : C.Terms) : WellFounded (fun x y : X => x < y) := by
  have key : ∀ s : C.Over (W X), C.th s ∈ W X := fun s => by
    induction s using ht.induction with
    | _ s ih =>
      refine Acc.intro _ fun y hy => ?_
      induction y using hg.2.induction with
      | _ y ihy =>
        obtain ⟨t, rfl⟩ := hg.1 y
        rcases hl _ _ hy with h | ⟨x, hx, h⟩
        · exact ih ⟨t, fun x hx => ihy x ⟨t, rfl, hx⟩ ((hb t x hx).trans hy)⟩ h
        · rcases h.eq_or_lt with h | h
          · exact h ▸ s.2 hx
          · exact (s.2 hx).inv h
  refine ⟨fun x => ?_⟩
  induction x using hg.2.induction with
  | _ x ih => obtain ⟨t, rfl⟩ := hg.1 x; exact key ⟨t, fun x hx => ih x ⟨t, rfl, hx⟩⟩

/-! ### Condensation -/

/-- The points generated with terms from the piece E. -/
inductive Pt (E : Set T) : X → Prop
  | mk (t : T) (h : t ∈ E) (hs : ∀ x ∈ C.supp t, Pt E x) : Pt E (C.th t)

/-- **Initial pieces above the gap give initial segments below it.** -/
theorem initial (hb : C.Below) (hl : C.Law) (hg : C.Gen) {E : Set T} (hE : ∀ s ∈ E, ∀ t, C.lt t s → t ∈ E) {x y : X} (hx : C.Pt E x) (h : y < x) : C.Pt E y := by
  induction y using hg.2.induction generalizing x with
  | _ y ih =>
    induction hx with
    | mk s hs hs' ihs =>
      obtain ⟨t, rfl⟩ := hg.1 y
      rcases hl _ _ h with l | ⟨z, hz, l⟩
      · exact .mk t (hE s hs t l) fun z hz => ih z ⟨t, rfl, hz⟩ (.mk s hs hs') ((hb t z hz).trans h)
      · rcases l.eq_or_lt with l | l
        · exact l ▸ hs' z hz
        · exact ihs z hz l

omit [LinearOrder X] in
/-- With finite supports and increasing pieces that exhaust T, the points are exhausted. -/
theorem exhaust (hg : C.Gen) (hf : ∀ t, (C.supp t).Finite) {E : ℕ → Set T} (hm : Monotone E) (hu : ∀ t, ∃ k, t ∈ E k) (x : X) : ∃ k, C.Pt (E k) x := by
  have mono : ∀ {a b : ℕ}, a ≤ b → ∀ {x}, C.Pt (E a) x → C.Pt (E b) x := fun h x hx => by
    induction hx with | mk t ht _ ih => exact .mk t (hm h ht) ih
  induction x using hg.2.induction with
  | _ x ih =>
    obtain ⟨t, rfl⟩ := hg.1 x
    choose! f hf' using fun z hz => ih z ⟨t, rfl, hz⟩
    obtain ⟨k, hk⟩ := hu t
    obtain ⟨m, hm'⟩ := ((hf t).image f).bddAbove
    exact ⟨max k m, .mk t (hm (le_max_left _ _) hk) fun z hz => mono ((hm' ⟨z, hz, rfl⟩).trans (le_max_right _ _)) (hf' z hz)⟩

/-- **The count below the gap.** -/
theorem type_le [WellFoundedLT X] (hb : C.Below) (hl : C.Law) (hg : C.Gen) (hf : ∀ t, (C.supp t).Finite) {E : ℕ → Set T} (hm : Monotone E) (hu : ∀ t, ∃ k, t ∈ E k)
    (hE : ∀ k, ∀ s ∈ E k, ∀ t, C.lt t s → t ∈ E k) {θ : Ordinal.{u}} (h : ∀ k, type (fun a b : {x // C.Pt (E k) x} => a < b) ≤ θ) :
    type (fun a b : X => a < b) ≤ θ := by
  by_contra c
  push Not at c
  obtain ⟨x, hx⟩ := typein_surj (fun a b : X => a < b) c
  obtain ⟨k, hk⟩ := C.exhaust hg hf hm hu x
  have : typein (fun a b : X => a < b) x < type (fun a b : {x // C.Pt (E k) x} => a < b) := by
    change type (Subrel (fun a b : X => a < b) fun z => z < x) < _
    refine type_lt_iff.2 ?_
    exact ⟨⟨⟨⟨fun z => ⟨z.1, C.initial hb hl hg (hE k) hk z.2⟩, fun a b e => Subtype.ext (congrArg (fun q : {x // C.Pt (E k) x} => q.1) e)⟩, Iff.rfl⟩, ⟨x, hk⟩,
      fun b => ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hb => ⟨⟨b.1, hb⟩, rfl⟩⟩⟩⟩
  exact (hx ▸ this).not_ge (h k)
end Data

/-! ### No law can be left out -/
open Data

theorem not_wf_dual : ¬ WellFounded (fun x y : ℕᵒᵈ => x < y) := fun h => by
  obtain ⟨m, -, hm⟩ := h.has_min Set.univ ⟨OrderDual.toDual 0, trivial⟩
  exact hm (OrderDual.toDual (OrderDual.ofDual m + 1)) trivial (OrderDual.toDual_lt_toDual.2 (Nat.lt_succ_self _))
theorem not_wf_int : ¬ WellFounded (fun x y : ℤ => x < y) := fun h => by
  obtain ⟨m, -, hm⟩ := h.has_min Set.univ ⟨0, trivial⟩
  exact hm (m - 1) trivial (sub_one_lt m)

theorem no_terms : ∃ C : Data ℕᵒᵈ ℕᵒᵈ, C.Below ∧ C.Law ∧ C.Gen ∧ ¬ WellFounded (fun x y : ℕᵒᵈ => x < y) :=
  ⟨⟨(· < ·), id, fun _ => ∅⟩, fun _ _ h => h.elim, fun _ _ h => .inl h, ⟨fun x => ⟨x, rfl⟩, ⟨fun x => ⟨_, fun _ ⟨_, _, h⟩ => h.elim⟩⟩⟩, not_wf_dual⟩
theorem no_law : ∃ C : Data ℕᵒᵈ ℕᵒᵈ, C.Below ∧ C.Gen ∧ C.Terms ∧ ¬ WellFounded (fun x y : ℕᵒᵈ => x < y) :=
  ⟨⟨fun _ _ => False, id, fun _ => ∅⟩, fun _ _ h => h.elim, ⟨fun x => ⟨x, rfl⟩, ⟨fun x => ⟨_, fun _ ⟨_, _, h⟩ => h.elim⟩⟩⟩, ⟨fun _ => ⟨_, fun _ h => h.elim⟩⟩, not_wf_dual⟩
/-- Without generation: each integer is the value of a term in which its predecessor occurs. -/
theorem no_gen : ∃ C : Data ℤ ℤ, C.Below ∧ C.Law ∧ (∀ x, ∃ t, C.th t = x) ∧ C.Terms ∧ ¬ WellFounded (fun x y : ℤ => x < y) :=
  ⟨⟨fun _ _ => False, id, fun x => {x - 1}⟩, fun s x h => by obtain rfl := h; exact sub_one_lt s, fun s t h => .inr ⟨s - 1, rfl, Int.le_sub_one_of_lt h⟩, fun x => ⟨x, rfl⟩,
    ⟨fun _ => ⟨_, fun _ h => h.elim⟩⟩, not_wf_int⟩
/-- Without `Below`: x₀ > x₁ > …, and in the term for x₍ₙ₊₁₎ the larger point xₙ occurs. -/
theorem no_below : ∃ C : Data ℕᵒᵈ ℕ, C.Law ∧ C.Gen ∧ C.Terms ∧ ¬ WellFounded (fun x y : ℕᵒᵈ => x < y) := by
  refine ⟨⟨fun t s => s = 0 ∧ t ≠ 0, OrderDual.toDual, fun n => {x | OrderDual.ofDual x + 1 = n}⟩, fun s t h => ?_, ⟨fun x => ⟨OrderDual.ofDual x, rfl⟩, ?_⟩, ?_, not_wf_dual⟩
  · have h : s < t := h
    rcases s with _ | s
    · exact .inl ⟨rfl, by omega⟩
    · exact .inr ⟨OrderDual.toDual s, rfl, OrderDual.toDual_le_toDual.2 (by omega)⟩
  · refine Subrelation.wf (r := InvImage (· < ·) fun x : ℕᵒᵈ => OrderDual.ofDual x) ?_ (InvImage.wf _ wellFounded_lt)
    rintro x y ⟨t, rfl, h⟩
    have h : OrderDual.ofDual x + 1 = t := h
    show OrderDual.ofDual x < t; omega
  · refine Subrelation.wf (r := InvImage (· < ·) fun t => if t.1 = 0 then 1 else 0) ?_ (InvImage.wf _ (wellFounded_lt (α := ℕ)))
    rintro x y ⟨h1, h2⟩
    simp [InvImage, h1, h2]

#print axioms Data.wellFounded
#print axioms Data.type_le
#print axioms no_below
#print axioms no_gen
end Foothills
