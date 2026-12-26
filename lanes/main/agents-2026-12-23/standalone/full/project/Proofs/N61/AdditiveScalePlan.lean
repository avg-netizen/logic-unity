-- Origin: logic-lineages, module Proofs.N61.AdditiveScalePlan; 140 of 175 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Veblen
import Proofs.N61.Reflection
import Proofs.N61.ZeroLanguage

/-! # AdditiveScalePlan

15 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61.AddScale:
`Proofs.N61.AddScale`, `value`, `width`, `out`, `constraints`, `layout`, `value_ge`, `layout_length`,
`layout_bounded`, `out_lt`, `constraints_scope`, `constraints_lower`, `constraints_realized`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

inductive AddScale where
  | base
  | sum (s t : AddScale)
  | growth (s : AddScale)

namespace AddScale

noncomputable def value (a : Ord) : AddScale → Ord
  | .base => a
  | .sum s t => s.value a + t.value a
  | .growth s => s.value a * ω

def width : AddScale → ℕ
  | .base => 0
  | .sum s t => s.width + t.width + 1
  | .growth s => s.width + 1

def out (start : ℕ) : AddScale → ℕ
  | .base => 0
  | .sum s t => start+s.width+t.width
  | .growth s => start+s.width

def constraints (start : ℕ) : AddScale → List Matrix
  | .base => []
  | .sum s t => s.constraints start ++ t.constraints (start+s.width) ++
    [.add (s.out start) (t.out (start+s.width)) (start+s.width+t.width)]
  | .growth s => s.constraints start ++ [.add (s.out start) (start+s.width) (start+s.width)]

noncomputable def layout (a : Ord) : AddScale → List Ord
  | .base => []
  | .sum s t => s.layout a ++ t.layout a ++ [s.value a+t.value a]
  | .growth s => s.layout a ++ [s.value a*ω]

theorem value_ge (s : AddScale) (a : Ord) : a ≤ s.value a := by
  induction s with
  | base => rfl
  | sum s t hs ht => exact hs.trans le_self_add
  | growth s hs =>
    change a ≤ s.value a * ω
    exact hs.trans (by simpa only [mul_one] using mul_le_mul_right one_lt_omega0.le (s.value a))

theorem layout_length (s : AddScale) (a : Ord) : (s.layout a).length=s.width := by
  induction s with
  | base => rfl
  | sum s t hs ht => simp [layout,width,hs,ht]; omega
  | growth s hs => simp [layout,width,hs]

theorem layout_bounded (s : AddScale) (a : Ord) {x : Ord} (h : x∈s.layout a) :
    x ≤ s.value a := by
  induction s with
  | base => simp [layout] at h
  | sum s t hs ht =>
    rw [layout,List.mem_append,List.mem_append] at h
    rcases h with (h|h)|h
    · exact (hs h).trans le_self_add
    · exact (ht h).trans le_add_self
    · exact le_of_eq (List.mem_singleton.mp h)
  | growth s hs =>
    rw [layout,List.mem_append] at h
    rcases h with h|h
    · change x ≤ s.value a*ω
      exact (hs h).trans (by simpa only [mul_one] using mul_le_mul_right one_lt_omega0.le (s.value a))
    · exact le_of_eq (List.mem_singleton.mp h)

theorem out_lt (s : AddScale) {start : ℕ} (hs : 0 < start) : s.out start < start+s.width := by
  cases s <;> simp [out,width,hs] <;> omega

theorem constraints_scope (s : AddScale) {start : ℕ} (hStart : 0 < start) :
    ∀ p∈s.constraints start, Matrix.inScope (start+s.width) p := by
  induction s generalizing start with
  | base => simp [constraints]
  | sum s t hs ht =>
    intro p hp
    simp only [constraints,List.mem_append,List.mem_singleton,width] at hp ⊢
    have hStart' : 0 < start+s.width := by omega
    rcases hp with (h|h)|rfl
    · exact matrix_scope_mono (by omega) (hs hStart p h)
    · exact matrix_scope_mono (by omega) (ht hStart' p h)
    · have H := out_lt s hStart
      have H' := out_lt t hStart'
      exact ⟨by omega,by omega,by omega⟩
  | growth s hs =>
    intro p hp
    simp only [constraints,List.mem_append,List.mem_singleton,width] at hp ⊢
    rcases hp with h|rfl
    · exact matrix_scope_mono (by omega) (hs hStart p h)
    · have H := out_lt s hStart
      exact ⟨by omega,by omega,by omega⟩

theorem constraints_lower {R : Rows} {A : ℕ → Prop} (s : AddScale) (v : ℕ → Ord) (start : ℕ)
    (h : ∀ p∈s.constraints start, p.eval R A true v) :
    s.value (v 0) ≤ v (s.out start) := by
  induction s generalizing start with
  | base => rfl
  | sum s t hs ht =>
    have hS : s.value (v 0) ≤ v (s.out start) :=
      hs start (fun p hp => h p (List.mem_append_left _ (List.mem_append_left _ hp)))
    have hT : t.value (v 0) ≤ v (t.out (start+s.width)) :=
      ht _ (fun p hp => h p (List.mem_append_left _ (List.mem_append_right _ hp)))
    have he := (h (.add (s.out start) (t.out (start+s.width)) (start+s.width+t.width))
      (List.mem_append_right _ (List.mem_singleton_self _))).2
    exact (add_le_add hS hT).trans_eq he
  | growth s hs =>
    have hS : s.value (v 0) ≤ v (s.out start) := hs start (fun p hp => h p (List.mem_append_left _ hp))
    have he := (h (.add (s.out start) (start+s.width) (start+s.width))
      (List.mem_append_right _ (List.mem_singleton_self _))).2
    exact (mul_le_mul_left hS _).trans (Ordinal.add_eq_right_iff_mul_omega0_le.mp he)

private theorem getD_append_head (L M : List Ord) {i : ℕ} (h : i < L.length) :
    (L++M).getD i 0=L.getD i 0 := by
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left h]

private theorem getD_append_tail (L M : List Ord) {i : ℕ} (h : L.length ≤ i) :
    (L++M).getD i 0=M.getD (i-L.length) 0 := by
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_right h]

theorem constraints_realized {R : Rows} {A : ℕ → Prop} (s : AddScale) (a : Ord) (v : ℕ → Ord) (start : ℕ)
    (hv : v 0=a) (hLayout : ∀ i < s.width, v (start+i)=(s.layout a).getD i 0) :
    v (s.out start)=s.value a ∧ ∀ p∈s.constraints start, p.eval R A true v := by
  induction s generalizing start with
  | base => exact ⟨hv,by simp [constraints]⟩
  | sum s t ihs iht =>
    have hS := ihs start (fun i hi => by
      rw [hLayout i (by simp [width]; omega),layout,
        getD_append_head _ _ (by rw [List.length_append,layout_length,layout_length]; omega),
        getD_append_head _ _ (by rwa [layout_length])])
    have hT := iht (start+s.width) (fun i hi => by
      rw [add_assoc,hLayout (s.width+i) (by simp [width]; omega),layout,
        getD_append_head _ _ (by rw [List.length_append,layout_length,layout_length]; omega),
        getD_append_tail _ _ (by rw [layout_length]; omega),layout_length,
        Nat.add_sub_cancel_left])
    have hOut : v (start+s.width+t.width)=s.value a+t.value a := by
      rw [add_assoc,hLayout (s.width+t.width) (by simp [width]),layout,
        getD_append_tail _ _ (by rw [List.length_append,layout_length,layout_length]),
        List.length_append,layout_length,layout_length,Nat.sub_self]
      rfl
    refine ⟨hOut,fun p hp => ?_⟩
    simp only [constraints,List.mem_append,List.mem_singleton] at hp
    rcases hp with (hp|hp)|rfl
    · exact hS.2 p hp
    · exact hT.2 p hp
    · exact ⟨rfl,by rw [hS.1,hT.1,hOut]⟩
  | growth s ih =>
    have hS := ih start (fun i hi => by
      rw [hLayout i (by simp [width]; omega),layout,getD_append_head _ _ (by rwa [layout_length])])
    have hOut : v (start+s.width)=s.value a*ω := by
      rw [hLayout s.width (by simp [width]),layout,getD_append_tail _ _ (by rw [layout_length]),
        layout_length,Nat.sub_self]
      rfl
    refine ⟨hOut,fun p hp => ?_⟩
    simp only [constraints,List.mem_append,List.mem_singleton] at hp
    rcases hp with hp|rfl
    · exact hS.2 p hp
    · refine ⟨rfl,?_⟩
      rw [hS.1,hOut]
      exact Ordinal.add_eq_right_iff_mul_omega0_le.mpr le_rfl

end AddScale

end Proofs.N61
