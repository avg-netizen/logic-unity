-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenPatternRank; 26 of 65 lines, cut by cut.py.
-- Author: Codex (note A-R1812, which presents the file).
import LogicUnity.CrossRepo.HeightWilkenPatternChain
import LogicUnity.CrossRepo.RnIndexOmegaOmega

/-! # HeightWilkenPatternRank

3 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenPattern:
`Anchored.lower_idx`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenPattern

open Ordinal Wilken2021 ConeWilkenCompare

open DotBuchholzWilken (Principal sumL_lt_of head_le_sumL)

open scoped Ordinal

variable {F : Frame} {N i j k n m : ℕ} {x y b : O}

variable {t s r a z : Trace} {xs ys : List Letter}

open OriginalProblems.Patterns

open RnSigmaBackAndForth (FinIso)

variable {R : Rows} {A B : ℕ → O} {u v c d e : O}

variable (hR : presents (· ≤ 2) false R)

open RnKappaIndex (root laws root_mem root_le canonical_lt_coreBound)

open RnIndexOmegaOmega (idxBelow idxBelow_mono idxBelow_eq_root idxBelow_le_val idxBelow_pos_of_pos idxBelow_lt_of_lt_root idxBelow_eq_valueIndex)

open Alexander313.Carlson (coreBound)

include hR

theorem root_positive (hy : 0 < y) : 0 < root (R 1) y := by
  have p := idxBelow_pos_of_pos hy
  rw [idxBelow_eq_root hR] at p
  exact p.trans_le (idxBelow_le_val _)

theorem value_le_idx (hN : 0 < N) (vt : Good F N t) (low : value F N t < F.Ω 1)
    (pl : Play R A 0 t 0 y) (hy : y < coreBound) : value F N t ≤ idxBelow y := by
  induction x : value F N t using WellFoundedLT.induction generalizing t y with
  | ind b ih =>
    apply le_of_forall_lt
    intro a ab
    have l := ab.trans_eq x.symm
    obtain ⟨s, z, vs, rfl, zy, q⟩ := shrink_zero hR hN vt low pl l
    obtain ⟨w, hw, pw⟩ := q.reflect hR (root_mem (laws hR) y)
      (fun k h => (Nat.not_lt_zero k h).elim) (root_positive hR (zero_le.trans_lt zy)) zy
    have lower := (hw.trans_le (root_le (laws hR) y)).trans hy
    exact (ih _ ab vs (l.trans low) pw lower rfl).trans_lt (idxBelow_lt_of_lt_root hR hy hw)

theorem Anchored.lower_idx (h : Anchored R A N) (F : Frame) (hN : 0 < N)
    (hc : A 0 < coreBound) : thetaSup F.Ω N 0 ≤ idxBelow (A 0) := by
  refine le_of_forall_lt fun x hx => ?_
  have pos := h.start_pos hR hN
  obtain ⟨t, y, vt, rfl, hy, pl⟩ := h.realize hR F hN hx pos
  obtain ⟨w, hw, pw⟩ := pl.reflect hR (root_mem (laws hR) (A 0))
    (fun k h => (Nat.not_lt_zero k h).elim) (root_positive hR pos) hy
  have lower := (hw.trans_le (root_le (laws hR) (A 0))).trans hc
  exact (value_le_idx hR hN vt (hx.trans (thetaSup_lt F.ladder hN)) pw lower).trans_lt
    (idxBelow_lt_of_lt_root hR hc hw)

end LogicUnity.CrossRepo.HeightWilkenPattern
