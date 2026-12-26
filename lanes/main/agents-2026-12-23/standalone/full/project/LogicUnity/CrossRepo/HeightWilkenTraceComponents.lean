-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceComponents; 48 of 91 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTraceOrder
import LogicUnity.CrossRepo.HeightWilkenTraceReady

/-! # HeightWilkenTraceComponents

13 of the 13 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Part.budget`, `Part.legal`, `Part.inherit`, `powers`, `powers_cons`, `components`, `call_powers`,
`component`.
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

def Part (j : ℕ) (a t : Trace) : Prop := a = t ∨ Exposed j a t

theorem Part.budget (g : Part j a t) : width a ≤ width t :=
  g.elim (fun h => (congrArg width h).le) (fun h => h.short.le)

theorem Part.legal (g : Part j a t) (v : Legal N (j+1) t) : Legal N (j+1) a :=
  g.elim (fun e => e.symm ▸ v) (fun h => (h.legal v).2)

theorem Part.inherit (g : Part j a t) (jk : k ≤ j) (p : Exposed k s a) : Exposed k s t :=
  g.elim (fun e => e ▸ p) (fun h => h.compose p jk)

theorem Part.sub (g : Part j a t) (p : Exposed j t s) : Part j a s := by
  rcases g with rfl|g
  · exact .inr p
  · exact .inr (p.compose g le_rfl)

noncomputable def powers (f : Trace → O) (l : List Trace) : O :=
  DotBuchholzWilken.sumL (l.map fun p => ω ^ f p)

theorem powers_nil (f : Trace → O) : powers f [] = 0 := rfl

theorem powers_cons (f : Trace → O) (a : Trace) (l : List Trace) :
    powers f (a::l) = ω ^ f a + powers f l := rfl

theorem powers_snoc (f : Trace → O) (l : List Trace) (t : Trace) :
    powers f (l ++ [t]) = powers f l + ω ^ f t := by
  induction l with
  | nil => simp [powers_cons, powers_nil]
  | cons a l ih => rw [List.cons_append, powers_cons, powers_cons, ih, add_assoc]

theorem components_ex (N j : ℕ) (t : Trace) :
    ∃ l, call N j t = powers (mass N) l ∧ ∀ a ∈ l, Part j a t := by
  induction m : width t using Nat.strong_induction_on generalizing t with
  | h n ih =>
    have lower (a : Trace) (g : Exposed j a t) :
        ∃ l, call N j a = powers (mass N) l ∧ ∀ s ∈ l, Part j s t := by
      obtain ⟨l, p, q⟩ := ih _ (g.short.trans_eq m) a rfl
      exact ⟨_, p, fun s h => (q _ h).sub g⟩
    rcases low_or_last N j t with h|⟨a, g, e⟩
    · have old : ∃ l, peak N j false t = powers (mass N) l ∧ ∀ s ∈ l, Part j s t := by
        rcases peak_mem N j false t with z|⟨a, g, z⟩
        · exact ⟨[], z, by simp⟩
        · rw [z]
          exact lower _ g.exposed
      obtain ⟨l, p, q⟩ := old
      refine ⟨l ++ [t], by rw [powers_snoc, h.eq, p], ?_⟩
      intro s h
      exact (List.mem_append.mp h).elim (q _) (fun g => .inl (List.mem_singleton.mp g))
    · rw [e]
      exact lower _ g.exposed

noncomputable def components (N j : ℕ) (t : Trace) : List Trace :=
  Classical.choose (components_ex N j t)

theorem call_powers (N j : ℕ) (t : Trace) :
    call N j t = powers (mass N) (components N j t) :=
  (Classical.choose_spec (components_ex N j t)).1

theorem component (h : a ∈ components N j t) : Part j a t :=
  (Classical.choose_spec (components_ex N j t)).2 a h

end LogicUnity.CrossRepo.HeightWilkenTrace
