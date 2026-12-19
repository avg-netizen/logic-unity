import LogicUnity.CrossRepo.Walls3LaneTopType
import LogicUnity.CrossRepo.Walls3CaseBElimination

/-!
# WALLS3 lane, round 2: `≤₁`-minimal points are never proper `≤₂`-sources

Claude lane (Opus 5.5), 2026-12-18.

1. `not_min1_of_rowTwo` (every `n ≥ 2`): if `κ <₂ c` then `κ` is not `Min1`. The parameter-free
   `Σ₂` sentence "some point `≤₁`-reaches every point above it" holds below `c` (witness `κ`,
   since `κ ≤₁ c`), so it holds below `κ`; its witness `x < κ` then reaches `κ` (row-one
   closure at the limit `κ`).
2. `leastNonPosWall_rowTwo_pred_ge_mul_omega` (every `n ≥ 2`): at a least non-positive hard wall
   `H₀` with `δ := prevWallSup rows H₀`, every `rows 2`-predecessor `q` of `H₀` satisfies
   `δ · ω ≤ q`. Below `δ` this is `Min1 δ`; at `δ` it is (1); on `(δ, δ·ω)` the `Min1`-shift
   `x ↦ δ + x` (an isomorphism on positive ordinals, with `δ + H₀ = H₀`) moves `q` down to
   `q - δ` and keeps `rows 2 (q - δ) H₀`.

So the witnesses `p` of `leastNonPosWall_three_top_shape`, and `q` in shape (A), all lie in the
absorbed band `[δ·ω, H₀)`.
-/

namespace LogicUnity.CrossRepo.Walls3LaneMin1Source

open Classical Ordinal OriginalProblems.Patterns Proofs.N61
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
  (IsLeastNonPosWall prevWallSup leastNonPosWall_sup_min1 leastNonPosWall_sup_lt)
open LogicUnity.CrossRepo.Walls3CaseBElimination (min1_shift_iff_N_all leastNonPosWall_absorb_sup)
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

/-- **`rows 2`-predecessors of a least counterexample lie in the absorbed band**
(every `n ≥ 2`): `prevWallSup rows H₀ * ω ≤ q` whenever `q < H₀` and `rows 2 q H₀`. -/
theorem leastNonPosWall_rowTwo_pred_ge_mul_omega {n : ℕ} (hR : presents (· ≤ n) false rows)
    (h2n : 2 ≤ n) {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀) :
    ∀ q, q < H₀ → rows 2 q H₀ → prevWallSup rows H₀ * ω ≤ q := by
  have h1n : 1 ≤ n := by omega
  set δ := prevWallSup rows H₀ with hδdef
  have hδmin : Min1 (rows 1) δ := leastNonPosWall_sup_min1 hR h1n hmin
  have hδlt : δ < H₀ := leastNonPosWall_sup_lt hR h1n hmin
  have habs : δ + H₀ = H₀ := (leastNonPosWall_absorb_sup hR h1n hmin).2.1
  have hH₀pos : 0 < H₀ := lt_of_le_of_lt zero_le hδlt
  intro q
  induction q using WellFoundedLT.induction with
  | _ q ih =>
  intro hqH h2q
  by_contra hlt
  push Not at hlt
  have h1q : rows 1 q H₀ := presented_row_down hR h1n h2n (by norm_num) h2q
  rcases lt_trichotomy q δ with hqδ | hqδ | hδq
  · exact hδmin q hqδ (rowOne_between hR h1n hqδ.le hδlt.le h1q)
  · subst hqδ
    exact not_min1_of_rowTwo hR h2n hqH h2q hδmin
  · have hq'eq : δ + (q - δ) = q := Ordinal.add_sub_cancel_of_le hδq.le
    have hq'pos : 0 < q - δ := by
      rcases eq_zero_or_pos (q - δ) with h | h
      · rw [h, add_zero] at hq'eq
        exact absurd hq'eq hδq.ne
      · exact h
    have hq'lt : q - δ < q := by
      by_contra hge
      push Not at hge
      have hle : δ + q ≤ q :=
        calc δ + q ≤ δ + (q - δ) := by gcongr
          _ = q := hq'eq
      have hfix : δ + q = q := le_antisymm hle le_add_self
      exact (not_le.mpr hlt) (Ordinal.add_eq_right_iff_mul_omega0_le.mp hfix)
    have h2q' : rows 2 (q - δ) H₀ := by
      have hsh := min1_shift_iff_N_all hR h1n hδmin (k := 2) (by norm_num) h2n hq'pos hH₀pos
      rw [hq'eq, habs] at hsh
      exact hsh.mp h2q
    exact (not_le.mpr hlt) ((ih (q - δ) hq'lt (hq'lt.trans hqH) h2q').trans hq'lt.le)

/-- The same bound for `rows 3`-predecessors. -/
theorem leastNonPosWall_rowThree_pred_ge_mul_omega {n : ℕ} (hR : presents (· ≤ n) false rows)
    (h3n : 3 ≤ n) {H₀ : O} (hmin : IsLeastNonPosWall rows n H₀) (q : O) (hqH : q < H₀)
    (h3q : rows 3 q H₀) : prevWallSup rows H₀ * ω ≤ q :=
  leastNonPosWall_rowTwo_pred_ge_mul_omega hR (by omega) hmin q hqH
    (presented_row_down hR (by omega) h3n (by norm_num) h3q)

end LogicUnity.CrossRepo.Walls3LaneMin1Source

#print axioms LogicUnity.CrossRepo.Walls3LaneMin1Source.not_min1_of_rowTwo
#print axioms LogicUnity.CrossRepo.Walls3LaneMin1Source.leastNonPosWall_rowTwo_pred_ge_mul_omega
#print axioms LogicUnity.CrossRepo.Walls3LaneMin1Source.leastNonPosWall_rowThree_pred_ge_mul_omega
