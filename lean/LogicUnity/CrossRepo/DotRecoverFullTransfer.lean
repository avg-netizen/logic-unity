import LogicUnity.CrossRepo.DotRecoverFullGrid
import Mathlib.Data.Finset.Lattice.Fold

namespace LogicUnity.CrossRepo.DotRecoverFullGrid
open Function
universe u v
namespace ShiftSystem

variable {α : Type u} [LinearOrder α] {β : Type v} [LinearOrder β]
variable (S : ShiftSystem α) (T : ShiftSystem β)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable section

def roof (x : ι→α) : ℕ := Finset.univ.sup (fun i=>S.height (x i))

theorem roof_ge (x : ι→α) (i : ι) : S.height (x i)≤S.roof x :=
  Finset.le_sup (f:=fun i=>S.height (x i)) (Finset.mem_univ i)

def align (x : ι→α) (i : ι) : α := S.f^[S.roof x-S.height (x i)] (x i)

def color (x : ι→α) (i : ι) : ℕ :=
  (Finset.univ.filter (fun j=>S.align x j<S.align x i)).card

theorem color_eq_of_align {x : ι→α} {i j : ι} (H : S.align x i=S.align x j) :
    S.color x i=S.color x j := by unfold color;rw [H]

theorem color_lt_of_align {x : ι→α} {i j : ι} (H : S.align x i<S.align x j) :
    S.color x i<S.color x j := by
  unfold color
  apply Finset.card_lt_card
  have Sub : Finset.univ.filter (fun k=>S.align x k<S.align x i) ⊆
      Finset.univ.filter (fun k=>S.align x k<S.align x j) := by
    intro k K
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at K ⊢
    exact K.trans H
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Sub,?_⟩
  intro Eq
  have M : i∈Finset.univ.filter (fun k=>S.align x k<S.align x j) := by simp [H]
  rw [←Eq] at M
  simp at M

theorem color_lt {x : ι→α} {i j : ι} :
    S.color x i<S.color x j ↔ S.align x i<S.align x j := by
  constructor
  · intro H
    rcases lt_trichotomy (S.align x i) (S.align x j) with L|E|G
    · exact L
    · exact (H.ne (S.color_eq_of_align E)).elim
    · exact (H.not_gt (S.color_lt_of_align G)).elim
  · exact S.color_lt_of_align

theorem color_eq {x : ι→α} {i j : ι} :
    S.color x i=S.color x j ↔ S.align x i=S.align x j := by
  constructor
  · intro E
    by_contra! H
    rcases lt_or_gt_of_ne H with L|G
    · exact ((S.color_lt_of_align L).ne E).elim
    · exact ((S.color_lt_of_align G).ne E.symm).elim
  · exact S.color_eq_of_align

/-- Transfer each tuple point to the same orbit height and its
order color. All colors are based on a single common alignment. -/
def transfer (x : ι→α) (i : ι) : β :=
  T.grid (S.height (x i)) (S.color x i)

theorem transfer_height (x : ι→α) (i : ι) :
    T.height (S.transfer T x i)=S.height (x i) :=
  T.grid_height _ _

theorem transfer_order (x : ι→α) (i j : ι) :
    S.transfer T x i<S.transfer T x j ↔ x i<x j := by
  rcases lt_trichotomy (S.height (x i)) (S.height (x j)) with L|E|H
  · have A := S.height_lt L
    have B := T.height_lt (show T.height (S.transfer T x i)<T.height (S.transfer T x j) by rw [S.transfer_height,S.transfer_height];exact L)
    simp [A,B]
  · unfold transfer
    rw [E,T.grid_same,S.color_lt]
    exact S.compare_same_height E (S.roof x)
  · have A := S.height_lt H
    have B := T.height_lt (show T.height (S.transfer T x j)<T.height (S.transfer T x i) by rw [S.transfer_height,S.transfer_height];exact H)
    simp [A.not_gt,B.not_gt]

/-- A source iterate graph is determined by orbit heights and
the equalities in the common alignment. -/
theorem source_edge (x : ι→α) (i j : ι) (m : ℕ) :
    S.f^[m] (x i)=x j ↔
      S.height (x j)=(if S.height (x i)=0 then 0 else S.height (x i)+m) ∧
      S.align x i=S.align x j := by
  by_cases Z : S.height (x i)=0
  · rw [if_pos Z,S.height_iterate_zero Z]
    constructor
    · intro E
      have H : S.height (x j)=0 := E ▸ Z
      exact ⟨H,by simp [align,S.height_iterate_zero Z,S.height_iterate_zero H,E]⟩
    · rintro ⟨H,E⟩
      simpa [align,S.height_iterate_zero Z,S.height_iterate_zero H] using E
  · rw [if_neg Z]
    have Pos : 0<S.height (x i) := by omega
    constructor
    · intro E
      have H : S.height (x j)=S.height (x i)+m := E ▸ S.height_iterate_pos Pos m
      refine ⟨H,?_⟩
      unfold align
      conv_rhs => rw [←E,←Function.iterate_add_apply]
      rw [S.height_iterate_pos Pos,show S.roof x-(S.height (x i)+m)+m=S.roof x-S.height (x i) by have := S.roof_ge x j;omega]
    · rintro ⟨H,E⟩
      have D : S.roof x-S.height (x j)+m=S.roof x-S.height (x i) := by have := S.roof_ge x j;omega
      apply (S.mono.iterate (S.roof x-S.height (x j))).injective
      rw [←Function.iterate_add_apply,D]
      exact E

theorem grid_edge (h k h' k' m : ℕ) :
    T.f^[m] (T.grid h k)=T.grid h' k' ↔
      h'=(if h=0 then 0 else h+m) ∧ k=k' := by
  rw [T.grid_iterate]
  constructor
  · intro E
    have H := congrArg T.height E
    rw [T.grid_height,T.grid_height] at H
    refine ⟨H.symm,?_⟩
    rw [H] at E
    exact (T.grid_same_eq _ _ _).mp E
  · rintro ⟨rfl,rfl⟩
    rfl

/-- All graph equations for all finite iterates, not merely the
finitely many named in a requested pattern, are transported exactly. -/
theorem transfer_edge (x : ι→α) (i j : ι) (m : ℕ) :
    T.f^[m] (S.transfer T x i)=S.transfer T x j ↔ S.f^[m] (x i)=x j := by
  unfold transfer
  rw [T.grid_edge,S.source_edge,S.color_eq]

#print axioms color_lt
#print axioms transfer_order
#print axioms source_edge
#print axioms transfer_edge
end
end ShiftSystem
end LogicUnity.CrossRepo.DotRecoverFullGrid
