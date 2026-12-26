-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceRight; 24 of 57 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTraceParameter

/-! # HeightWilkenTraceRight

3 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`right_lt`, `omega_lt_input`.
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

open ConeWilkenCompare (param_parts)

open DotBuchholzWilken (sumL Desc Heads parts_ex parts_injective merge merge_mem merge_desc merge_sum)

theorem right_param (h : Param F N j b (x + y)) (p : Principal y) :
    Param F N j b y := by
  obtain ⟨l, e, a, c⟩ := parts_ex x
  obtain ⟨r, d, m, q, f⟩ := param_parts h
  have py : Heads [y] := fun _ hy => (List.mem_singleton.mp hy).symm ▸ p
  have z : Heads (merge l [y]) := fun _ g => (merge_mem g).elim (c _) (py _)
  have g : sumL (merge l [y]) = sumL r := by
    rw [merge_sum a py, e, d]
    simp [sumL]
  have s := parts_injective (merge_desc a (by simp)) m z q g
  apply f
  rw [← s]
  simp [merge]

theorem right_lt (hj : j < N) (h : theta F.Ω N j (x + y) < F.Ω (j+1))
    (p : Principal y) (b : y < F.Ω (j+1)) : y < theta F.Ω N j (x + y) := by
  have c : Param F N j (theta F.Ω N j (x+y)) (x+y) :=
    mem_param_hull hj F.ladder le_rfl h.le (theta_spec hj h).2.1 (self_mem hj h)
  exact (lt_theta_iff hj h).mpr ⟨(right_param c p).mono zero_le le_rfl, b⟩

theorem omega_lt_input (h : j < N) (p : Before F N j s u y) (q : Script F N (j+1) s x) :
    F.Ω j < theta F.Ω N j (input F j x y) := by
  have b : 0 < input F j x y := ((F.ladder.pos _).trans_le le_self_add).trans_le le_self_add
  nth_rw 1 [← theta_zero h F.ladder]
  exact theta_lt_theta h b (theta_bound h (input_term h p q))
    (Hull.zero_mem F.ladder) ((theta_zero h F.ladder).trans_lt (F.ladder.lt_succ _))

end LogicUnity.CrossRepo.HeightWilkenTrace
