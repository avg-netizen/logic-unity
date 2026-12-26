-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceShiftOrder; 33 of 65 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTraceShiftHull
import LogicUnity.CrossRepo.HeightWilkenTraceShiftSums

/-! # HeightWilkenTraceShiftOrder

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`shift_compare`, `weigh_compare`.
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

theorem argument_strict (H : ShiftAtoms L n) (ij : i ≤ j)
    (p : Legal N (j+1) s) (q : Legal N (j+1) t) (h : width s + width t ≤ n)
    (l : atom N j s < atom N j t) : shifted L j s < shifted L j t := by
  rw [shifted_high L ij t]
  refine shifted_lt L ij p ?_ ((argument_align L H p q h).lt (index_lt l))
  intro a g
  have va := (g.legal p).2
  have w := g.short
  have e := (H va q (by omega)).lt ((atom_mono (g.le_call N)).trans_lt l)
  rw [shifted_high L ij, shifted_high L ij] at e
  exact lt_of_not_ge fun m => e.not_ge (psiN_mono _ _ m)

theorem shift_atoms (n : ℕ) : ShiftAtoms L n := by
  induction n with
  | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro j k s t vs vt b
    rcases lt_trichotomy j k with l|rfl|l
    · exact .of_lt (atom_separate _ l _ _) (shifted_separate L l vs vt)
    · rcases lt_or_ge j i with ji|ij
      · rw [shifted_low L ji, shifted_low L ji]
        exact L.align ji ji vs vt
      refine ⟨argument_strict L ih ij vs vt (by omega), ?_,
        argument_strict L ih ij vt vs (by omega)⟩
      intro e
      have c := le_antisymm (vt.index_le e.le) (vs.index_le e.ge)
      rw [shifted_high L ij, shifted_high L ij, (argument_align L ih vs vt (by omega)).eq c]
    · exact (Align.of_lt (atom_separate _ l _ _) (shifted_separate L l vt vs)).symm

theorem shift_compare (p : Legal N (j+1) s) (q : Legal N (k+1) t) :
    Align (atom N j s) (atom N k t) (shifted L j s) (shifted L k t) :=
  shift_atoms L _ p q (Nat.lt_succ_self _)

theorem weigh_compare (p : Legal N j s) (q : Legal N k t) :
    Align (mass N s) (mass N t) (weigh L s) (weigh L t) :=
  weigh_align L (shift_atoms L _) p q le_rfl

end LogicUnity.CrossRepo.HeightWilkenTrace
