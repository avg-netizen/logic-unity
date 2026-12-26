-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceShiftSums; 64 of 95 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTracePower
import LogicUnity.CrossRepo.HeightWilkenTraceShift

/-! # HeightWilkenTraceShiftSums

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`ShiftAtoms`, `weigh_positive`, `weigh_align`, `argument_align`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

open ConeBuchholzNCardinal hiding O

open O6Gain2 (E ep plus pow)

open ConeDownUniformLower (psiN_mono)

open DotBuchholzWilken (Principal)

open ConeDownJointStack (nestN nestN_of_lt nestN_bounds nestN_lt_of_hull genHull_natMul_baseN genHull_nestN bound_cap)

open ConeWilkenCompare (Seen)

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a z : Trace}

variable {R : Rows} {A B : ℕ → O}

variable (L : Scale N i)

def ShiftAtoms (L : Scale N i) (n : ℕ) : Prop :=
  ∀ {j k s t}, Legal N (j+1) s → Legal N (k+1) t → width s + width t < n →
    Align (atom N j s) (atom N k t) (shifted L j s) (shifted L k t)

theorem weigh_positive (v : Legal N l t) (h : t ≠ .nil) : 0 < weigh L t := by
  cases t with
  | nil => exact (h rfl).elim
  | cons k p r =>
    rw [weigh_cons]
    exact (shifted_principal L v.parts.2.2.1).1.trans_le le_self_add

theorem weigh_align (H : ShiftAtoms L n) (p : Legal N j s) (q : Legal N k t)
    (h : width s + width t ≤ n) :
    Align (mass N s) (mass N t) (weigh L s) (weigh L t) := by
  induction m : width s + width t using Nat.strong_induction_on generalizing s t with
  | h r ih =>
    by_cases es : s = .nil
    · subst s
      by_cases et : t = .nil
      · subst t
        exact .of_eq rfl rfl
      rw [weigh_nil]
      exact .of_lt (mass_pos et _) (weigh_positive L q et)
    by_cases et : t = .nil
    · subst t
      rw [weigh_nil]
      exact (Align.of_lt (mass_pos es _) (weigh_positive L p es)).symm
    cases s with
    | nil => contradiction
    | cons l a r =>
      cases t with
      | nil => contradiction
      | cons b w z =>
        obtain ⟨_, _, va, vr⟩ := p.parts
        obtain ⟨_, _, vw, vz⟩ := q.parts
        simp only [width] at m h
        have C := H va vw (by omega)
        rcases lt_trichotomy (atom N l a) (atom N b w) with d|e|d
        · have f := ih (width r + width (.cons b w z)) (by rw [width]; omega)
            vr q (by rw [width]; omega) rfl
          rw [weigh_cons]
          exact f.absorb (c := atom N l a) (d := shifted L l a)
            (by rw [mass_cons, ← add_assoc, (atom_principal ..).2.add_eq_right d])
            (by rw [weigh_cons, ← add_assoc,
              (shifted_principal L vw).2.add_eq_right (C.lt d)])
        · have f := ih (width r + width z) (by omega) vr vz (by omega) rfl
          rw [mass_cons, mass_cons, weigh_cons, weigh_cons, e, C.eq e]
          exact f.shift _ _
        · have f := ih (width (.cons l a r) + width z) (by rw [width]; omega)
            p vz (by rw [width]; omega) rfl
          rw [weigh_cons L b]
          exact (f.symm.absorb (c := atom N b w) (d := shifted L b w)
            (by rw [mass_cons, ← add_assoc, (atom_principal ..).2.add_eq_right d])
            (by rw [weigh_cons, ← add_assoc,
              (shifted_principal L va).2.add_eq_right (C.gt d)])).symm

theorem argument_align (H : ShiftAtoms L n) (p : Legal N (j+1) s) (q : Legal N (j+1) t)
    (h : width s + width t ≤ n) :
    Align (call N j s) (call N j t) (argument L j s) (argument L j t) := by
  rw [call_powers, call_powers]
  have old : Align (powers (mass N) (components N j s)) (powers (mass N) (components N j t))
      (powers (weigh L) (components N j s)) (powers (weigh L) (components N j t)) := by
    apply powers_compare
    intro a ha b hb
    exact weigh_align L H ((component ha).legal p) ((component hb).legal q)
      ((Nat.add_le_add (component ha).budget (component hb).budget).trans h)
  simpa only [zero_add, argument] using old.shift 0 (ceiling N i (j-i+1))

end LogicUnity.CrossRepo.HeightWilkenTrace
