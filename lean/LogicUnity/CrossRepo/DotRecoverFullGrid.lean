import Mathlib.Order.Hom.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace LogicUnity.CrossRepo.DotRecoverFullGrid
open Function
universe u v

/-- One increasing self-map with a cofinal first orbit and enough
parallel seeds. No assumptions about its action between orbit points. -/
structure ShiftSystem (α : Type u) [LinearOrder α] where
  f : α→α
  c : ℕ→α
  mono : StrictMono f
  order : StrictMono c
  cofinal : ∀ x,∃ n,x<c n
  next : ∀ n,f (c n)=c (n+1)
  fixed : ∀ x,x<c 0→f x=x
  lo : ℕ↪o α
  hi : ℕ↪o α
  lo_bound : ∀ k,lo k<c 0
  hi_lower : ∀ k,c 0≤hi k
  hi_upper : ∀ k,hi k<c 1

namespace ShiftSystem

variable {α : Type u} [LinearOrder α] (S : ShiftSystem α)
noncomputable section

def height (x : α) : ℕ := Nat.find (S.cofinal x)

theorem height_spec (x : α) : x<S.c (S.height x) :=
  Nat.find_spec (S.cofinal x)

theorem below_height {x : α} {n : ℕ} (h : n<S.height x) : S.c n≤x :=
  le_of_not_gt (Nat.find_min (S.cofinal x) h)

theorem height_zero {x : α} : S.height x=0 ↔ x<S.c 0 := by
  constructor
  · intro H; simpa [H] using S.height_spec x
  · intro H; exact Nat.eq_zero_of_le_zero (Nat.find_min' (S.cofinal x) H)

theorem height_succ {x : α} {n : ℕ} : S.height x=n+1 ↔ S.c n≤x ∧ x<S.c (n+1) := by
  constructor
  · intro H
    exact ⟨S.below_height (by omega),by simpa [H] using S.height_spec x⟩
  · rintro ⟨L,U⟩
    have Up : S.height x≤n+1 := Nat.find_min' (S.cofinal x) U
    refine le_antisymm Up ?_
    by_contra! H
    have E := (S.order.monotone (show S.height x≤n by omega)).trans L
    exact (S.height_spec x).not_ge E

theorem height_f_zero {x : α} (h : S.height x=0) : S.f x=x :=
  S.fixed x (S.height_zero.mp h)

theorem height_f_pos {x : α} (h : 0<S.height x) :
    S.height (S.f x)=S.height x+1 := by
  obtain ⟨n,H⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  have B := S.height_succ.mp H
  rw [H]
  apply S.height_succ.mpr
  rw [←S.next n,←S.next (n+1)]
  exact ⟨S.mono.monotone B.1,S.mono B.2⟩

theorem height_iterate_zero {x : α} (h : S.height x=0) (k : ℕ) :
    S.f^[k] x=x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,S.height_f_zero h]

theorem height_iterate_pos {x : α} (h : 0<S.height x) (k : ℕ) :
    S.height (S.f^[k] x)=S.height x+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',S.height_f_pos (by omega : 0<S.height (S.f^[k] x)),ih]
    omega

theorem height_lt {x y : α} (H : S.height x<S.height y) : x<y :=
  (S.height_spec x).trans_le (S.below_height H)

theorem height_eq_of_eq {x y : α} (H : x=y) : S.height x=S.height y := congrArg S.height H

theorem compare_same_height {x y : α} (h : S.height x=S.height y) (N : ℕ) :
    S.f^[N-S.height x] x<S.f^[N-S.height y] y ↔ x<y := by
  rw [h]
  exact (S.mono.iterate _).lt_iff_lt

def grid (h k : ℕ) : α :=
  if h=0 then S.lo k else S.f^[h-1] (S.hi k)

theorem grid_height (h k : ℕ) : S.height (S.grid h k)=h := by
  by_cases H : h=0
  · simp only [grid,if_pos H,H]
    exact S.height_zero.mpr (S.lo_bound k)
  · have B : S.height (S.hi k)=1 := S.height_succ.mpr ⟨S.hi_lower k,S.hi_upper k⟩
    simp only [grid,if_neg H]
    rw [S.height_iterate_pos (by omega : 0<S.height (S.hi k)),B]
    omega

theorem grid_same (h : ℕ) (k l : ℕ) :
    S.grid h k<S.grid h l ↔ k<l := by
  unfold grid
  split
  · exact S.lo.lt_iff_lt
  · exact ((S.mono.iterate _).lt_iff_lt).trans S.hi.lt_iff_lt

theorem grid_same_eq (h k l : ℕ) : S.grid h k=S.grid h l ↔ k=l := by
  constructor
  · intro E
    by_contra H
    rcases lt_or_gt_of_ne H with L|L
    · exact ((S.grid_same h k l).mpr L).ne E
    · exact ((S.grid_same h l k).mpr L).ne E.symm
  · rintro rfl; rfl

theorem grid_iterate (h k m : ℕ) :
    S.f^[m] (S.grid h k)=S.grid (if h=0 then 0 else h+m) k := by
  by_cases H : h=0
  · rw [if_pos H,←H,S.height_iterate_zero (by rw [S.grid_height,H])]
  · rw [if_neg H]
    have H' : h+m≠0 := by omega
    simp only [grid,if_neg H,if_neg H']
    rw [←Function.iterate_add_apply,show m+(h-1)=h+m-1 by omega]

#print axioms height_succ
#print axioms height_iterate_pos
#print axioms grid_height
#print axioms grid_iterate
end
end ShiftSystem
end LogicUnity.CrossRepo.DotRecoverFullGrid
