-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceShift; 61 of 102 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTraceBlocks
import LogicUnity.CrossRepo.HeightWilkenTraceComponents
import LogicUnity.CrossRepo.HeightWilkenTraceSums

/-! # HeightWilkenTraceShift

13 of the 13 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Scale`, `Scale.empty`, `weigh`, `shifted`, `argument`, `shifted_low`, `shifted_high`, `weigh_nil`,
`weigh_cons`, `shifted_principal`, `shifted_separate`.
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

/-- The first i ranks, read in a countable interval. -/
structure Scale (N i : ℕ) where
  read : ℕ → Trace → O
  bound : ∀ {j t}, j < i → Legal N (j+1) t → read j t < ceiling N i 0
  principal : ∀ {j t}, j < i → Legal N (j+1) t → Principal (read j t)
  align : ∀ {j k s t}, j < i → k < i → Legal N (j+1) s → Legal N (k+1) t →
    Align (atom N j s) (atom N k t) (read j s) (read k t)

noncomputable def Scale.empty (N : ℕ) : Scale N 0 where
  read := fun _ _ => 0
  bound := fun h => (Nat.not_lt_zero _ h).elim
  principal := fun h => (Nat.not_lt_zero _ h).elim
  align := fun h => (Nat.not_lt_zero _ h).elim

variable (L : Scale N i)

noncomputable def proposed (j : ℕ) (t : Trace) (f : Trace → O) : O :=
  if j < i then L.read j t else
    psiN (N+1) (j-i) (ceiling N i (j-i+1) + powers f (components N j t))

noncomputable def weigh : Trace → O
  | .nil => 0
  | .cons j p r =>
    proposed L j p (fun s => if _h : width s ≤ width p then weigh s else 0) + weigh r
termination_by t => width t
decreasing_by
  all_goals simp only [width]; omega

noncomputable def shifted (j : ℕ) (t : Trace) : O := proposed L j t (weigh L)

noncomputable def argument (j : ℕ) (t : Trace) : O :=
  ceiling N i (j-i+1) + powers (weigh L) (components N j t)

theorem shifted_low (h : j < i) (t : Trace) : shifted L j t = L.read j t := if_pos h

theorem shifted_high (h : i ≤ j) (t : Trace) :
    shifted L j t = psiN (N+1) (j-i) (argument L j t) := if_neg h.not_gt

theorem weigh_nil : weigh L .nil = 0 := by rw [weigh]

theorem weigh_cons (j : ℕ) (t r : Trace) :
    weigh L (.cons j t r) = shifted L j t + weigh L r := by
  rw [weigh, shifted, proposed, proposed]
  unfold powers
  have e :
      (components N j t).map (fun s => ω ^ (if _h : width s ≤ width t then weigh L s else 0)) =
        (components N j t).map (fun s => ω ^ weigh L s) := by
    apply List.map_congr_left
    intro a h
    simp only [dif_pos (component h).budget]
  rw [e]

theorem shifted_principal (v : Legal N (j+1) t) : Principal (shifted L j t) := by
  rcases lt_or_ge j i with h|h
  · rw [shifted_low L h]
    exact L.principal h v
  · rw [shifted_high L h]
    exact ⟨ep (psiN_E ..), plus (psiN_E ..)⟩

theorem shifted_between (p : i ≤ j) (t : Trace) :
    ceiling N i 0 ≤ shifted L j t := by
  rw [shifted_high L p]
  exact ceiling_le_psi _ _ _ le_self_add

theorem shifted_separate (p : j < k) (vs : Legal N (j+1) s) (vt : Legal N (k+1) t) :
    shifted L j s < shifted L k t := by
  rcases lt_or_ge j i with ji|ij
  · rcases lt_or_ge k i with ki|ik
    · rw [shifted_low L ji, shifted_low L ki]
      exact (L.align ji ki vs vt).lt (atom_separate _ p _ _)
    · rw [shifted_low L ji]
      exact (L.bound ji vs).trans_le (shifted_between L ik t)
  · rw [shifted_high L ij, shifted_high L (ij.trans p.le)]
    exact ((psiN_spec ..).2.1.trans_le (baseN_mono (show j-i < k-i by omega))).trans
      (psiN_spec ..).1

end LogicUnity.CrossRepo.HeightWilkenTrace
