-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenPatternOccurrences; 76 of 109 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenPatternTrace

/-! # HeightWilkenPatternOccurrences

13 of the 13 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenPattern:
`Outer`, `Visible`, `Outer.visible`, `Visible.valid`, `Visible.good`, `Visible.smaller`, `Visible.inner`,
`Outer.le`, `Outer.le_head`, `head_unique`, `head_cases`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenPattern

open Ordinal Wilken2021 ConeWilkenCompare

open DotBuchholzWilken (Principal sumL_lt_of head_le_sumL)

open scoped Ordinal

variable {F : Frame} {N i j k n m : ℕ} {x y b : O}

variable {t s r a z : Trace} {xs ys : List Letter}

inductive Outer (i : ℕ) (s : Trace) : Trace → Prop
  | here {r : Trace} : Outer i s (.cons i s r)
  | rest {j : ℕ} {a r : Trace} : Outer i s r → Outer i s (.cons j a r)

inductive Visible (i : ℕ) (s : Trace) : Trace → Prop
  | here {r : Trace} : Visible i s (.cons i s r)
  | rest {j : ℕ} {a r : Trace} : Visible i s r → Visible i s (.cons j a r)
  | inside {j : ℕ} {a r : Trace} : i < j → Visible i s a → Visible i s (.cons j a r)

theorem Outer.visible (h : Outer i s t) : Visible i s t := by
  induction h with
  | here => exact .here
  | rest _ ih => exact .rest ih

theorem Outer.mem (F : Frame) (N : ℕ) (h : Outer i s t) :
    collapse F N i (letters F N s) ∈ letters F N t := by
  induction h with
  | here => exact List.mem_cons_self
  | rest _ ih => exact List.mem_cons_of_mem _ ih

theorem Visible.valid (h : Visible i s t) (v : Good F N t) :
    i < N ∧ Good F N s ∧ value F N s < F.Ω (i+2) := by
  induction h with
  | here => exact ⟨v.parts.1, v.parts.2.1, v.parts.2.2.1⟩
  | rest _ ih => exact ih v.parts.2.2.2.1
  | inside _ _ ih => exact ih v.parts.2.1

theorem Visible.good (h : Visible i s t) (v : Good F N t) : Good F N (single i s) :=
  Good.letter (h.valid v).1 (h.valid v).2.1 (h.valid v).2.2

theorem Visible.smaller (h : Visible i s t) : width (single i s) ≤ width t := by
  induction h with
  | @here r =>
    have w : 2 ≤ width r := by
      cases r with
      | nil => exact le_rfl
      | cons j a t => rw [width]; have p := width_pos a; omega
    simp only [single, width]
    omega
  | rest _ ih => rw [width]; omega
  | inside _ _ ih => rw [width]; omega

theorem Visible.inner (h : Visible i s t) (ji : j < i) (g : Visible j a s) :
    Visible j a t := by
  induction h with
  | here => exact .inside ji g
  | rest _ ih => exact .rest ih
  | inside ij _ ih => exact .inside (ji.trans ij) ih

theorem Outer.le (h : Outer i s t) (F : Frame) (N : ℕ) : headV F N i s ≤ value F N t :=
  head_le_sumL (List.mem_map_of_mem (h.mem F N))

theorem Outer.le_head (h : Outer i s (.cons j a r)) (v : Good F N (.cons j a r)) :
    headV F N i s ≤ headV F N j a := by
  cases h with
  | here => exact le_rfl
  | rest h => exact v.parts.2.2.2.2 _ (h.mem F N)

theorem head_unique (v : Good F N (.cons i t r)) (w : Good F N (.cons j a z))
    (e : headV F N i t = headV F N j a) : i = j ∧ t = a := by
  obtain ⟨hi, vt, _⟩ := v.parts
  obtain ⟨hj, va, _⟩ := w.parts
  obtain ⟨l, g⟩ := theta_unique hi hj (vt.upper hi) (va.upper hj) e
  exact ⟨l, vt.unique va g⟩

theorem head_lt_value (v : Good F N (.cons i t r)) (w : Good F N (.cons j a z))
    (e : headV F N i t < headV F N j a) :
    value F N (.cons i t r) < value F N (.cons j a z) := by
  have p : Principal (headV F N j a) :=
    ⟨(F.ladder.pos _).trans_le (Omega_le_theta w.parts.1 F.ladder), theta_principal w.parts.1 F.ladder⟩
  refine lt_of_lt_of_le (b := headV F N j a) ?_ le_self_add
  apply sumL_lt_of p
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  rcases List.mem_cons.mp hq with l|l
  · rw [l]
    exact e
  · exact (v.parts.2.2.2.2 _ l).trans_lt e

theorem head_cases (v : Good F N (.cons i t r)) (w : Good F N (.cons j a z))
    (e : value F N (.cons i t r) < value F N (.cons j a z)) :
    headV F N i t < headV F N j a ∨ (i = j ∧ t = a ∧ value F N r < value F N z) := by
  rcases lt_trichotomy (headV F N i t) (headV F N j a) with l|l|l
  · exact Or.inl l
  · obtain ⟨rfl, rfl⟩ := head_unique v w l
    rw [value_cons, value_cons, add_lt_add_iff_left] at e
    exact Or.inr ⟨rfl, rfl, e⟩
  · exact (lt_asymm e (head_lt_value w v l)).elim

end LogicUnity.CrossRepo.HeightWilkenPattern
