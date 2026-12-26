-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceSuffix; 45 of 83 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTraceHull
import LogicUnity.CrossRepo.HeightWilkenTraceOrder

/-! # HeightWilkenTraceSuffix

8 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Suffix`, `Suffix.budget`, `Suffix.legal`, `Suffix.low`, `Suffix.take`, `peel`, `split_left`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

open ConeBuchholzNCardinal hiding O

open O6Gain2 (E ep plus pow)

open ConeDownUniformLower (psiN_mono)

open DotBuchholzWilken (Principal)

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a z : Trace}

variable {R : Rows} {A B : ℕ → O}

inductive Suffix (s : Trace) : Trace → Prop
  | refl : Suffix s s
  | step {k : ℕ} {p r : Trace} : Suffix s r → Suffix s (.cons k p r)

theorem Suffix.budget (h : Suffix s t) : width s ≤ width t := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [width]; omega

theorem Suffix.legal (h : Suffix s t) (v : Legal N i t) : Legal N i s := by
  induction h with
  | refl => exact v
  | step _ ih => exact ih v.parts.2.2.2

theorem Suffix.low (h : Suffix s t) (g : Low N j x t) : Low N j x s := by
  induction h with
  | refl => exact g
  | step _ ih => exact ih g.rest

theorem Suffix.take (h : Suffix s t) (q : Play R A i t u y) : Play R A i s u y := by
  induction h generalizing u with
  | refl => exact q
  | step _ ih =>
    cases q with
    | cons _ l _ v _ w => exact (ih w).weaken (l.le.trans v.le)

theorem peel (px : Principal x) (h : x ≤ mass N t) :
    ∃ k a r, Suffix (.cons k a r) t ∧ x ≤ atom N k a ∧ mass N t = atom N k a + mass N r := by
  induction t with
  | nil => exact (px.1.not_ge h).elim
  | cons j p s _ ih =>
    rcases lt_or_ge (atom N j p) x with u|u
    · have le := le_of_not_gt fun m => h.not_gt (px.2 u m)
      obtain ⟨k, a, r, w, l, e⟩ := ih le
      refine ⟨k, a, r, w.step, l, ?_⟩
      rw [mass_cons, e, ← add_assoc, (atom_principal ..).2.add_eq_right (u.trans_le l)]
    · exact ⟨j, p, s, .refl, u, rfl⟩

theorem Suffix.trans {p q r : Trace} (h : Suffix p q) (l : Suffix q r) : Suffix p r := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih.step

theorem split_left (px : Principal x) (h : x + y ≤ mass N t) :
    ∃ r, Suffix r t ∧ y ≤ mass N r ∧ x + mass N r ≤ mass N t := by
  obtain ⟨k, a, r, v, l, e⟩ := peel px (le_self_add.trans h)
  rcases l.eq_or_lt with l|l
  · rw [e, ← l] at h
    exact ⟨r, (show Suffix r (.cons k a r) from .step .refl).trans v,
      (add_le_add_iff_left _).mp h, by rw [e,l]⟩
  · refine ⟨t, .refl, le_add_self.trans h, ?_⟩
    rw [e, ← add_assoc, (atom_principal ..).2.add_eq_right l]

end LogicUnity.CrossRepo.HeightWilkenTrace
