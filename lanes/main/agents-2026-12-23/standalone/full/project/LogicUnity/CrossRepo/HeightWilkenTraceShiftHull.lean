-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceShiftHull; 41 of 73 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTracePower
import LogicUnity.CrossRepo.HeightWilkenTraceShift

/-! # HeightWilkenTraceShiftHull

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`shifted_lt`.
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

theorem weigh_seen (ij : i ≤ j) (v : Legal N l t) (b : ceiling N i (j-i+1) ≤ d)
    (h : ∀ a, Exposed j a t → argument L j a < d) :
    Seen (N+1) (j-i) d (weigh L t) := by
  induction m : width t using Nat.strong_induction_on generalizing l t with
  | h n ih =>
    cases t with
    | nil =>
      rw [weigh_nil]
      exact ConeWilkenCompare.seen_zero ..
    | cons k p r =>
      obtain ⟨_, hk, vp, vr⟩ := v.parts
      rw [weigh_cons]
      rw [width] at m
      have z := ih (width r) (by omega) vr (fun _ g => h _ g.rest) rfl
      refine .add ?_ z
      rcases lt_or_ge k i with ki|ik
      · rw [shifted_low L ki]
        exact .old ((L.bound ki vp).trans_le (ceiling_le_psi _ _ _ b))
      rw [shifted_high L ik]
      rcases lt_or_ge k j with kj|jk
      · exact .old (((psiN_spec ..).2.1.trans_le
          (baseN_mono (show k-i < j-i by omega))).trans (psiN_spec ..).1)
      have a : Seen (N+1) (j-i) d (argument L k p) := by
        refine .add (ceiling_visible _ _ (by omega) d) (powers_seen ?_)
        intro u g
        have w := (component g).budget
        exact ih (width u) (by omega) ((component g).legal vp)
          (fun _ e => h _ (((component g).inherit jk e).inner jk)) rfl
      rcases jk.eq_or_lt with rfl|jk
      · exact .old (psiN_lt_of_hull (h p (.here ..)) a)
      · exact .app (psiN_mem_fsN (by omega) (by omega)) a

theorem shifted_lt (ij : i ≤ j) (v : Legal N (j+1) t)
    (h : ∀ a, Exposed j a t → argument L j a < d) (l : argument L j t < d) :
    shifted L j t < psiN (N+1) (j-i) d := by
  rw [shifted_high L ij]
  have b : ceiling N i (j-i+1) ≤ d := le_self_add.trans l.le
  apply psiN_lt_of_hull l
  refine .add (ceiling_visible _ _ le_rfl d) (powers_seen ?_)
  intro u g
  exact weigh_seen L ij ((component g).legal v) b
    (fun _ e => h _ ((component g).inherit le_rfl e))

end LogicUnity.CrossRepo.HeightWilkenTrace
