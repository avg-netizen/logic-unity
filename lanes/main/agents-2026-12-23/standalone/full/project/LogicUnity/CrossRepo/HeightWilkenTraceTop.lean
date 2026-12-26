-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceTop; 42 of 76 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTraceHull
import LogicUnity.CrossRepo.HeightWilkenTraceOrder

/-! # HeightWilkenTraceTop

3 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`top_call`.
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

theorem top_mass_aux (v : Legal (j+1) i t) (g : Low (j+1) j x t) :
    mass (j+1) t < psiN (j+1) j x := by
  induction t with
  | nil => exact ep (psiN_E ..)
  | cons k p r _ ih =>
    obtain ⟨_, h, vp, vr⟩ := v.parts
    refine plus (psiN_E ..) ?_ (ih vr g.rest)
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|l
    · exact vp.strict (g _ (.here ..))
    · exact ((psiN_spec ..).2.1.trans_le (baseN_mono l)).trans (psiN_spec ..).1

theorem top_previous (v : Legal (j+1) i t) :
    Low (j+1) j (ω ^ mass (j+1) t) t := by
  induction t generalizing i with
  | nil =>
    rintro _ ⟨_, g⟩
    cases g
  | cons k p r ip ir =>
    obtain ⟨_, hk, vp, vr⟩ := v.parts
    have inner (eq : k = j) : call (j+1) j p < ω ^ mass (j+1) (.cons k p r) := by
      subst k
      have low := ip vp
      have step (h : Bool) : peak (j+1) j h p < ω ^ mass (j+1) p :=
        peak_lt (opow_pos _ omega0_pos) fun _ g => low _ g.exposed
      have e : call (j+1) j p = ω ^ mass (j+1) p := by
        rw [call_eq, (isPrincipal_add_omega0_opow _).add_eq_right (step false),
          max_eq_left (step true).le]
      have b : mass (j+1) p < atom (j+1) j p := by
        rw [atom,e]
        exact top_mass_aux vp low
      rw [e]
      exact (isNormal_opow one_lt_omega0).strictMono (b.trans_le le_self_add)
    rintro a ⟨_, g⟩
    cases g with
    | here => exact inner rfl
    | rest g =>
      exact (ir vr _ g.exposed).trans_le ((isNormal_opow one_lt_omega0).monotone le_add_self)
    | inner l g => exact (g.le_call _).trans_lt (inner (by omega))

theorem top_call (v : Legal (j+1) i t) : call (j+1) j t = ω ^ mass (j+1) t := by
  have step (h : Bool) : peak (j+1) j h t < ω ^ mass (j+1) t :=
    peak_lt (opow_pos _ omega0_pos) fun _ g => top_previous v _ g.exposed
  rw [call_eq, (isPrincipal_add_omega0_opow _).add_eq_right (step false),
    max_eq_left (step true).le]

end LogicUnity.CrossRepo.HeightWilkenTrace
