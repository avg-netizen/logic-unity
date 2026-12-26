-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceGap; 33 of 59 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTraceLift

/-! # HeightWilkenTraceGap

3 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`input_lt`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

open Wilken2021

open ConeWilkenCompare (Frame Param)

open DotBuchholzWilken (Principal)

variable {F : Frame}

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a z : Trace}

variable {R : Rows} {A B : ℕ → O}

theorem Script.gap (p : Script F N i t y) (hi : i < N)
    (b : u < y) (l : x < F.Ω i) : u + x < y := by
  induction t generalizing u y with
  | nil => cases p; exact (b.not_ge zero_le).elim
  | cons k a r _ ih =>
    cases p with
    | @cons _ _ _ _ z w ki h q =>
      let d := stretch F N i k z
      rcases lt_or_ge u d with e|e
      · have px := h.valid.stretch_principal (i := i)
        exact (px.2 e (l.trans_le (h.valid.stretch_base ki hi))).trans_le le_self_add
      · have E := Ordinal.add_sub_cancel_of_le e
        have f : u-d < w := (add_lt_add_iff_left d).mp (E.trans_lt b)
        nth_rw 1 [← E]
        rw [add_assoc]
        exact (add_lt_add_iff_left d).mpr (ih q f)

theorem Before.top (h : Before F (j+1) j t u x)
    (p : Split u (mass (j+1) t) (call (j+1) j t)) (v : Legal (j+1) (j+1) t) :
    x = 0 := by
  have e := p.top v
  cases h with
  | zero => rfl
  | use g _ => exact ((call_pos ..).ne' e).elim

theorem input_lt (hj : j < N) (s : Script F N (j+1) t y)
    (h : Before F N j a u b) (p : Split u (mass N a) (call N j a))
    (v : Legal N (j+1) a) (l : x < y) (d : O) :
    input F j x b < input F j y d := by
  rw [input, input, add_assoc, add_assoc, add_lt_add_iff_left]
  apply lt_of_lt_of_le _ le_self_add
  rcases (show j+1 ≤ N from hj).eq_or_lt with e|e
  · subst N
    rwa [h.top p v, add_zero]
  · exact s.gap e l h.good.2

end LogicUnity.CrossRepo.HeightWilkenTrace
