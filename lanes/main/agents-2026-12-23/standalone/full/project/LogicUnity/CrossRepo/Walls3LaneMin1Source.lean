-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3LaneMin1Source; 41 of 131 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import LogicUnity.CrossRepo.Walls3GeneralCofinalReflection

/-! # Walls3LaneMin1Source

3 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Walls3LaneMin1Source:
`not_min1_of_rowTwo`.
-/

namespace LogicUnity.CrossRepo.Walls3LaneMin1Source

open Classical Ordinal OriginalProblems.Patterns Proofs.N61

open LogicUnity.CrossRepo.RnKappaIndex (Min1)

open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier (IsLeastNonPosWall prevWallSup leastNonPosWall_sup_min1 leastNonPosWall_sup_lt)

open LogicUnity.CrossRepo.Walls3GeneralCofinalReflection (rowOne_of_cofinal_rowOne)

abbrev O := Ordinal.{0}

variable {rows : Rows}

/-- Matrix `¬ (x ≤ t ∧ ¬ x ≤₁ t)` with `t` at index 0 and `x` at index 1. -/
def reachAllMatrix : Matrix := .neg (.conj (.le 1 0) (.neg (.row 1 1 0)))

/-- **`≤₁`-minimal points are never proper `≤₂`-sources** (every `n ≥ 2`). -/
theorem not_min1_of_rowTwo {n : ℕ} (hR : presents (· ≤ n) false rows) (h2n : 2 ≤ n)
    {κ c : O} (hκc : κ < c) (h2 : rows 2 κ c) : ¬ Min1 (rows 1) κ := by
  intro hmin
  have h1n : 1 ≤ n := by omega
  have h1 : rows 1 κ c := presented_row_down hR h1n h2n (by norm_num) h2
  have hlim : Order.IsSuccLimit κ :=
    strict_row_source_isLimit hR (j := 2) (by norm_num) h2n hκc h2
  have hs : reachAllMatrix.inScope ([1, 1].sum + 0) := by
    simp [reachAllMatrix, Matrix.inScope]
  have htr := ((hR.2 2 (by norm_num) h2n κ c).mp h2).2 [1, 1] (by simp) 0 reachAllMatrix hs
    (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hc : sigma rows (· ≤ n) false c reachAllMatrix [1, 1] (fun _ => 0) := by
    refine ⟨fun _ => κ, fun _ => hκc, ?_⟩
    rintro ⟨t, ht, hev⟩
    apply hev
    simp only [sigma, reachAllMatrix, Matrix.eval]
    simp only [Nat.lt_irrefl, Nat.zero_lt_one, dite_true, dite_false, Nat.sub_self,
      not_and]
    intro hle hneg
    exact hneg h1n (rowOne_between hR h1n hle (ht 0).le h1)
  obtain ⟨x, hx, hall⟩ := htr.mpr hc
  have hreach : ∀ y < κ, x 0 ≤ y → rows 1 (x 0) y := by
    intro y hy hxy
    by_contra hno
    refine hall ⟨fun _ => y, fun _ => hy, ?_⟩
    simp only [sigma, reachAllMatrix, Matrix.eval]
    simp only [Nat.lt_irrefl, Nat.zero_lt_one, dite_true, dite_false, Nat.sub_self,
      not_and]
    intro h
    exact h hxy (fun _ => hno)
  have hxκ : rows 1 (x 0) κ := by
    refine rowOne_of_cofinal_rowOne hR h1n (hx 0) fun y hy => ?_
    have hm : max y (x 0) < κ := max_lt hy (hx 0)
    refine ⟨Order.succ (max y (x 0)),
      lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _), hlim.succ_lt hm, ?_⟩
    exact hreach _ (hlim.succ_lt hm) ((le_max_right _ _).trans (Order.le_succ _))
  exact hmin (x 0) (hx 0) hxκ

end LogicUnity.CrossRepo.Walls3LaneMin1Source
