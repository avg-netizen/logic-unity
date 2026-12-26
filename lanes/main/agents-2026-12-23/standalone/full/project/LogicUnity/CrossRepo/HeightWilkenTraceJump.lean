-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceJump; 91 of 133 lines, cut by cut.py.
-- Author: Codex (note A-R1814, which presents the file).
import LogicUnity.CrossRepo.HeightWilkenTraceScore

/-! # HeightWilkenTraceJump

10 of the 10 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Jump`, `Jump.left`, `Jump.right`, `Jump.budget`, `Jump.old`, `Occ.jump`, `Jump.legal`, `Jump.lower`,
`Jump.prior`.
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

inductive Jump (j : ℕ) (a : Trace) : Trace → Trace → Prop
  | here : Jump j a (single j a) (single (j+1) .nil)
  | rest {k : ℕ} {p r s : Trace} : Jump j a r s → Jump j a (.cons k p r) (.cons k p s)
  | inner {k : ℕ} {r s : Trace} : j < k → Jump j a r s → Jump j a (single k r) (single k s)

variable {p q w : Trace} {h : Bool}

theorem Jump.left (D : Jump j a s z) : s ≠ .nil := by cases D <;> simp [single]

theorem Jump.right (D : Jump j a s z) : z ≠ .nil := by cases D <;> simp [single]

theorem Jump.budget (D : Jump j a s z) : width z ≤ width s := by
  induction D with
  | here =>
    have : 2 ≤ width a := by
      cases a with
      | nil => exact le_rfl
      | cons k p r => rw [width]; have := width_pos p; omega
    simp only [single, width]
    omega
  | rest _ ih | inner _ _ ih => simp only [single, width]; omega

theorem Jump.old (D : Jump j a s z) : Occ j a true s := by
  induction D with
  | here => exact Occ.here (r := .nil)
  | rest _ ih => exact .rest ih
  | inner jk _ ih => exact Occ.inner (r := .nil) jk.le ih

theorem Occ.jump (g : Occ j a true s) (N : ℕ) :
    ∃ q z, Jump j q s z ∧ call N j a ≤ call N j q := by
  generalize h : true = f at g
  induction g with
  | @here r =>
    obtain rfl := blank_iff.mp h.symm
    exact ⟨_, _, .here, le_rfl⟩
  | rest _ ih =>
    obtain ⟨q, z, D, l⟩ := ih h
    exact ⟨_, _, .rest D, l⟩
  | @inner r p k f jk g ih =>
    obtain ⟨rfl, e⟩ := Bool.and_eq_true_iff.mp h.symm
    obtain rfl := blank_iff.mp e
    rcases jk.eq_or_lt with rfl|jk
    · exact ⟨_, _, .here, g.le_call N⟩
    obtain ⟨q, z, D, l⟩ := ih rfl
    exact ⟨_, _, .inner jk D, l⟩

theorem Jump.legal (D : Jump j a s z) (v : Legal N i s) (h : j+1 ≤ i) (b : j+1 < N) :
    Legal N i z := by
  induction D generalizing i with
  | here => exact ⟨h, b, trivial, trivial⟩
  | rest _ ih =>
    obtain ⟨ki, kN, g, t⟩ := v.parts
    exact ⟨ki, kN, g, ih t h⟩
  | inner jk _ ih =>
    obtain ⟨ki, kN, g, t⟩ := v.parts
    exact ⟨ki, kN, ih g (by omega), t⟩

theorem blank_false (h : t ≠ .nil) : blank t = false := by cases t <;> simp_all [blank]

theorem Jump.lower (D : Jump j a s z) (ij : i ≤ j) (g : Occ i p h z) :
    Occ i p false s := by
  induction D generalizing h with
  | here =>
    cases g with
    | here => omega
    | inner _ g | rest g => cases g
  | @rest k t r w D ih =>
    cases g with
    | here => exact (blank_false D.left) ▸ (Occ.here (j := i) (a := p) (r := r))
    | rest g => exact .rest (ih g)
    | @inner _ _ _ f l g =>
      have z : (f && blank r) = false := by rw [blank_false D.left, Bool.and_false]
      exact z ▸ (Occ.inner (r := r) l g)
  | inner jk _ ih =>
    cases g with
    | here => omega
    | rest g => cases g
    | inner l g => exact (ih g).inner l

theorem Jump.prior (D : Jump j a s z) (jk : j < k) (g : Occ k p false z) :
    Occ k p false s := by
  generalize e : false = f at g
  rw [← e]
  induction D generalizing f with
  | here =>
    cases g with
    | here => contradiction
    | inner _ g | rest g => cases g
  | @rest l t r w D ih =>
    cases g with
    | here => exact (blank_false D.left) ▸ (Occ.here (j := k) (a := p) (r := r))
    | rest g => exact .rest (ih _ e g)
    | @inner _ _ _ f l g =>
      have z : (f && blank r) = false := by rw [blank_false D.left, Bool.and_false]
      exact z ▸ (Occ.inner (r := r) l g)
  | inner _ _ ih =>
    cases g with
    | here => contradiction
    | rest g => cases g
    | inner l g =>
      rw [blank, Bool.and_true] at e
      exact (ih _ e g).inner l

end LogicUnity.CrossRepo.HeightWilkenTrace
