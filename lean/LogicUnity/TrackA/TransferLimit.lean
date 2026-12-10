import LogicUnity.TrackA.LevelTwo

/-!
# LogicUnity.TrackA.TransferLimit

The ordinal content of the six-row pattern `Σ₃` of notes A-R18: three roots followed by
the continuation row `(2, 5, 6, 7)/1` with critical point at the base.

Its transient chain ends in `N(0)³ N(5) C(5,6) T(5,6,7) N(7)`, whose fundamental sequence
expands (Theorem R″ of the notes, outside Lean) to the unit forests `Q j`, `j = 2^m`: two
roots, and a third root with one child carrying `j` units, the limit forest of each being
one limit row that carries a copy of everything the child had before.

Kernel-checked here: `iSup_useq` (the values of the child have supremum `φ(2,0)`) and
`sigma3_limit`: the unit forests `Q (2^m)` have ranks below `φ(2,0)`, monotone, with
supremum `φ(2,0)`.
-/

namespace LogicUnity.TrackA

open Ordinal Order U

/-- Value of the child after `j` units: `u₀ = 0`, `u_{j+1} = J_{ω^{u_j}}(u_j)`. -/
noncomputable def useq : ℕ → Ordinal.{0}
  | 0 => 0
  | j + 1 => J (ω ^ useq j) (useq j)

theorem useq_lt_succ (j : ℕ) : useq j < useq (j + 1) := lt_J _ _

theorem useq_mono : Monotone useq := monotone_nat_of_le_succ fun j => (useq_lt_succ j).le

theorem one_le_useq (j : ℕ) : 1 ≤ useq (j + 1) :=
  Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le (useq_lt_succ j))

theorem eps_useq_le (j : ℕ) : ε_ (useq (j + 1)) ≤ useq (j + 2) := by
  show _ ≤ J (ω ^ useq (j + 1)) (useq (j + 1))
  have hω : ω ≤ ω ^ useq (j + 1) := by
    have := opow_le_opow_right omega0_pos (one_le_useq j)
    simpa using this
  have h0 : J (ω ^ useq (j + 1)) 0 ≤ J (ω ^ useq (j + 1)) (useq (j + 1)) :=
    J_mono_right _ zero_le
  rw [J_zero_of_omega_le hω] at h0
  refine le_trans (eps_mono ?_) h0
  exact (right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0)

theorem useq_lt_phi20 : ∀ j, useq j < phi20
  | 0 => veblen_pos
  | j + 1 => fp_J_lt eps_phi20 (fp_opow_lt eps_phi20 (useq_lt_phi20 j)) (useq_lt_phi20 j)

theorem iSup_useq : ⨆ j, useq j = phi20 := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun j => (useq_lt_phi20 j).le
  · set σ := ⨆ j, useq j with hσ
    have hsup : ε_ (⨆ j, useq j) = ⨆ j, ε_ (useq j) :=
      (isNormal_veblen 1).map_iSup Ordinal.bddAbove_of_small
    have hle : ε_ σ ≤ σ := by
      rw [hσ, hsup]
      apply Ordinal.iSup_le
      intro j
      cases j with
      | zero =>
        exact ((eps_mono (useq_mono (Nat.zero_le 1))).trans (eps_useq_le 0)).trans
          (Ordinal.le_iSup useq 2)
      | succ j => exact (eps_useq_le j).trans (Ordinal.le_iSup useq (j + 2))
    have hfix : ε_ σ = σ := le_antisymm hle (right_le_veblen 1 σ)
    obtain ⟨z, hz⟩ := fp_mem_range hfix
    exact hz ▸ veblen_le_veblen_iff_right.2 zero_le

/-- The items of the child after `j` units: each unit's limit forest is one limit row
carrying a copy of the items so far. -/
def Items : ℕ → U
  | 0 => .nil
  | j + 1 => .unit (Items j) (.child .nil (Items j))

theorem t_Items : ∀ j, t (Items j) = useq j
  | 0 => rfl
  | j + 1 => by
    show J (t (U.child U.nil (Items j))) (t (Items j)) = useq (j + 1)
    have : t (U.child U.nil (Items j)) = ω ^ useq j := by
      show t U.nil + ω ^ t (Items j) = _
      rw [t_Items j]; simp [t]
    rw [this, t_Items j]; rfl

/-- Two roots, and a third root with one child carrying `Items j`. -/
def Q (j : ℕ) : U := .child (.child (.child .nil .nil) .nil) (.child .nil (Items j))

theorem useq_le_Q (j : ℕ) : useq j ≤ t (Q j) := by
  show useq j ≤ t (U.child (U.child U.nil U.nil) U.nil) + ω ^ t (U.child U.nil (Items j))
  refine le_trans ?_ le_add_self
  have : t (U.child U.nil (Items j)) = ω ^ useq j := by
    show t U.nil + ω ^ t (Items j) = _
    rw [t_Items j]; simp [t]
  rw [this]
  exact (right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0)

theorem Q_mono : Monotone fun j => t (Q j) := fun j k h => by
  show t (U.child (U.child U.nil U.nil) U.nil) + ω ^ t (U.child U.nil (Items j)) ≤
    t (U.child (U.child U.nil U.nil) U.nil) + ω ^ t (U.child U.nil (Items k))
  refine (add_le_add_iff_left _).2 (opow_le_opow_right omega0_pos ?_)
  show t U.nil + ω ^ t (Items j) ≤ t U.nil + ω ^ t (Items k)
  rw [t_Items, t_Items]
  exact (add_le_add_iff_left _).2 (opow_le_opow_right omega0_pos (useq_mono h))

/-- **`φ(2,0)` as the limit of the fundamental sequence of `Σ₃`**: each `Q (2^m)` is a
unit forest with rank `t (Q (2^m)) < φ(2,0)`, the ranks increase, their supremum is
`φ(2,0)`. -/
theorem sigma3_limit :
    (∀ m : ℕ, HasRankU (Q (2 ^ m)) (t (Q (2 ^ m)))) ∧
    (∀ m : ℕ, t (Q (2 ^ m)) < phi20) ∧
    (Monotone fun m : ℕ => t (Q (2 ^ m))) ∧
    ⨆ m : ℕ, t (Q (2 ^ m)) = phi20 := by
  refine ⟨fun m => theorem_J _, fun m => t_lt_phi20 _,
    fun a b h => Q_mono (Nat.pow_le_pow_right (by norm_num) h), ?_⟩
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => (t_lt_phi20 _).le
  · rw [← iSup_useq]
    exact Ordinal.iSup_le fun j =>
      ((useq_le_Q j).trans (Q_mono (Nat.lt_two_pow_self).le)).trans
        (Ordinal.le_iSup (fun m => t (Q (2 ^ m))) j)

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.iSup_useq
#print axioms LogicUnity.TrackA.sigma3_limit
