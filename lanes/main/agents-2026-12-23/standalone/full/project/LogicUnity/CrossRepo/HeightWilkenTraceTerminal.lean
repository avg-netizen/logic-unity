-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceTerminal; 72 of 104 lines, cut by cut.py.
-- Author: Codex (note A-R1819, which presents the file).
import LogicUnity.CrossRepo.HeightWilkenTraceHull
import LogicUnity.CrossRepo.HeightWilkenTraceJump
import LogicUnity.CrossRepo.HeightWilkenTraceOrder

/-! # HeightWilkenTraceTerminal

5 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Jump.last_old`, `Jump.last_new`, `call_one_le`, `Jump.can_raise`.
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

variable {p q w : Trace} {h : Bool}

theorem Jump.last_old (D : Jump j q s z) (jk : j < k) (g : Occ k p true s) :
    ∃ b, Occ k b true z ∧ Jump j q p b := by
  generalize e : true = f at g
  rw [← e]
  induction D generalizing f with
  | here =>
    cases g with
    | here => omega
    | inner l g => omega
    | rest g => cases g
  | rest D ih =>
    cases g with
    | here => exact (D.left (blank_iff.mp e.symm)).elim
    | rest g =>
      obtain ⟨b, h, p⟩ := ih _ e g
      exact ⟨b, .rest h, p⟩
    | inner _ g => exact (D.left (blank_iff.mp (Bool.and_eq_true_iff.mp e.symm).2)).elim
  | @inner l r w h D ih =>
    cases g with
    | here => exact ⟨_, Occ.here (r := .nil), D⟩
    | rest g => cases g
    | inner a g =>
      rw [blank, Bool.and_true] at e
      obtain ⟨b, h, p⟩ := ih _ e g
      exact ⟨b, Occ.inner (r := .nil) a h, p⟩

theorem Jump.last_new (D : Jump j q s z) (jk : j < k) (g : Occ k p true z) :
    p = .nil ∨ ∃ b, Occ k b true s ∧ Jump j q b p := by
  generalize e : true = f at g
  rw [← e]
  induction D generalizing f with
  | here =>
    cases g with
    | here => exact Or.inl rfl
    | inner _ g | rest g => cases g
  | rest D ih =>
    cases g with
    | here => exact (D.right (blank_iff.mp e.symm)).elim
    | rest g =>
      rcases ih _ e g with h|⟨b,h,p⟩
      · exact Or.inl h
      · exact Or.inr ⟨b, .rest h, p⟩
    | inner _ g => exact (D.right (blank_iff.mp (Bool.and_eq_true_iff.mp e.symm).2)).elim
  | @inner l r w h D ih =>
    cases g with
    | here => exact Or.inr ⟨_, Occ.here (r := .nil), D⟩
    | rest g => cases g
    | inner a g =>
      rw [blank, Bool.and_true] at e
      rcases ih _ e g with h|⟨b,h,p⟩
      · exact Or.inl h
      · exact Or.inr ⟨b, Occ.inner (r := .nil) a h, p⟩

theorem Jump.atom_le (D : Jump j q s z) (N : ℕ) : atom N j q ≤ mass N s := by
  induction D with
  | here => exact (mass_single ..).symm.le
  | rest _ ih => exact ih.trans le_add_self
  | inner jk _ _ => exact (atom_separate _ jk _ _).le.trans le_self_add

theorem call_one_le (N j : ℕ) (t : Trace) : 1 ≤ call N j t :=
  by simpa using Order.succ_le_of_lt (call_pos N j t)

theorem Jump.can_raise (D : Jump j q s z) (v : Legal N i t)
    (g : Low N j (call N j q) t) (e : mass N s ≤ mass N t) : j+1 < N := by
  by_contra h
  have upper : mass N t < atom N j q := by
    clear e
    induction t with
    | nil => exact (atom_principal ..).1
    | cons k a r _ ih =>
      have kn := v.parts.2.1
      refine (atom_principal ..).2 ?_ (ih v.parts.2.2.2 g.rest)
      rcases (show k ≤ j by omega).eq_or_lt with rfl|l
      · exact v.parts.2.2.1.strict (g _ (.here ..))
      · exact atom_separate _ l _ _
  exact upper.not_ge ((D.atom_le _).trans e)

end LogicUnity.CrossRepo.HeightWilkenTrace
