-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceBlocks; 26 of 70 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.ConeWilkenUpperExact
import LogicUnity.CrossRepo.HeightWilkenPatternTrace

/-! # HeightWilkenTraceBlocks

7 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`ceiling`, `ceiling_E`, `ceiling_eq`, `ceiling_visible`, `ceiling_step`, `ceiling_small`, `ceiling_le_psi`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single)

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

noncomputable def ceiling (N i k : ℕ) : O :=
  nestN (N+1) k (baseN (N+1) * (i : O))

theorem ceiling_E (h : k ≤ N) (i : ℕ) : E (ceiling N i k) :=
  (nestN_bounds (Nat.lt_succ_of_le h) _).2.2

theorem ceiling_eq (h : k ≤ N) (i : ℕ) :
    ceiling N i k = psiN (N+1) k (ceiling N i (k+1)) :=
  nestN_of_lt (Nat.lt_succ_of_le h) _

theorem ceiling_visible (N i : ℕ) (h : j ≤ k) (d : O) :
    Seen (N+1) j d (ceiling N i (k+1)) :=
  genHull_nestN (genHull_natMul_baseN (ep (psiN_E ..)) i) _ (Nat.lt_succ_of_le h)

theorem ceiling_step (N i k : ℕ) : ceiling N i k < ceiling N (i+1) k := by
  apply nestN_lt_of_hull _ (fun _ _ h => genHull_natMul_baseN (ep (nestN_bounds h _).2.2) _)
  rw [Nat.cast_succ, mul_add_one]
  exact lt_add_of_pos_right _ (omegaN_pos _)

theorem ceiling_small (N i : ℕ) : ceiling N i 0 < Wilken2021.oneInf Wilken2021.stdΩ := by
  rw [ConeWilkenUpper.W_eq_O, ← ConeDownJointStack.stack_eq]
  apply lt_of_lt_of_le _ (Ordinal.le_iSup _ N)
  exact nestN_lt_of_hull (bound_cap _ _) (fun _ _ h =>
    genHull_natMul_baseN (ep (nestN_bounds h _).2.2) _)

theorem ceiling_le_psi (N i k : ℕ) (h : ceiling N i (k+1) ≤ d) :
    ceiling N i 0 ≤ psiN (N+1) k d := by
  rcases Nat.eq_zero_or_pos k with rfl|l
  · rw [ceiling_eq (Nat.zero_le N)]
    exact psiN_mono _ _ h
  · exact ((nestN_bounds (Nat.zero_lt_succ N) _).2.1.trans_le
      (baseN_mono l)).le.trans (psiN_spec ..).1.le

end LogicUnity.CrossRepo.HeightWilkenTrace
