-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceHull; 54 of 93 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTraceScore

/-! # HeightWilkenTraceHull

11 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Legal.strict`, `Legal.index_le`, `index_lt`, `atom_mono`, `atom_separate`, `rank_le`, `atom_principal`,
`mass_pos`.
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

open ConeWilkenCompare (Seen seen_zero seen_max)

theorem seen_peak (h : ∀ a, Exposed j a t → Seen N i d (call N j a)) (f : Bool) :
    Seen N i d (peak N j f t) := by
  rcases peak_mem N j f t with z|⟨a, g, z⟩
  · rw [z]
    exact seen_zero ..
  · rw [z]
    exact h _ g.exposed

theorem seen_call (p : Seen N i d (mass N t))
    (h : ∀ a, Exposed j a t → Seen N i d (call N j a)) :
    Seen N i d (call N j t) :=
  seen_max (.add (seen_peak h _) (.exp p)) (seen_peak h _)

theorem Legal.seen (v : Legal N l t) (p : ∀ a, Exposed i a t → call N i a < d) :
    Seen N i d (mass N t) ∧
      ∀ j, i ≤ j → ∀ a, Exposed j a t → Seen N i d (call N j a) := by
  induction t generalizing l with
  | nil =>
    refine ⟨seen_zero .., ?_⟩
    rintro _ _ _ ⟨_, g⟩
    cases g
  | cons k a r iha ihr =>
    obtain ⟨_, hk, va, vr⟩ := v.parts
    obtain ⟨mr, cr⟩ := ihr vr (fun b g => p _ g.rest)
    have cm (ik : i ≤ k) := iha va (fun b g => p _ (g.inner ik))
    have head (ik : i ≤ k) := seen_call (cm ik).1 ((cm ik).2 k ik)
    constructor
    · refine .add ?_ mr
      rcases lt_trichotomy k i with ki|rfl|ik
      · exact .old (((psiN_spec ..).2.1.trans_le (baseN_mono ki)).trans (psiN_spec ..).1)
      · exact .old (psiN_lt_of_hull (p _ (.here ..)) (head le_rfl))
      · exact .app (psiN_mem_fsN ik hk) (head ik.le)
    · rintro j ij b ⟨_, g⟩
      cases g with
      | here => exact head ij
      | rest g => exact cr _ ij _ g.exposed
      | inner jk g => exact (cm (ij.trans jk)).2 _ ij _ g.exposed

theorem Legal.strict (v : Legal N l t) (h : call N i t < d) : atom N i t < psiN N i d := by
  obtain ⟨p, q⟩ := v.seen (i := i) (d := d) (fun _ g => (g.le_call N).trans_lt h)
  exact psiN_lt_of_hull h (seen_call p (q i le_rfl))

theorem Legal.index_le (v : Legal N l t) (h : atom N i s ≤ atom N i t) :
    call N i s ≤ call N i t := le_of_not_gt (fun e => (v.strict e).not_ge h)

theorem index_lt (h : atom N i s < atom N i t) : call N i s < call N i t :=
  lt_of_not_ge fun e => h.not_ge (psiN_mono _ _ e)

theorem atom_mono (h : call N i s ≤ call N i t) : atom N i s ≤ atom N i t :=
  psiN_mono _ _ h

theorem atom_separate (N : ℕ) (ij : i < j) (s t : Trace) : atom N i s < atom N j t :=
  ((psiN_spec ..).2.1.trans_le (baseN_mono ij)).trans (psiN_spec ..).1

theorem rank_le (h : atom N i s ≤ atom N j t) : i ≤ j :=
  le_of_not_gt fun e => (atom_separate _ e _ _).not_ge h

theorem atom_principal (N i : ℕ) (s : Trace) : Principal (atom N i s) :=
  ⟨ep (psiN_E ..), plus (psiN_E ..)⟩

theorem mass_pos (ne : t ≠ .nil) (N : ℕ) : 0 < mass N t := by
  cases t with
  | nil => exact (ne rfl).elim
  | cons k a r => exact (atom_principal N k a).1.trans_le le_self_add

end LogicUnity.CrossRepo.HeightWilkenTrace
