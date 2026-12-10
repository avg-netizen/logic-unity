import LogicUnity.TrackA.UnitRange

/-!
# LogicUnity.TrackA.Phi20Limit

`φ(2,0)` as the supremum of the ranks of an explicit sequence of unit forests (notes
A-R14).

`Lam j` is a limit forest built by `j` steps of "add a limit row carrying a unit whose
limit forest is a copy of everything so far"; `P j` is the root–child pair whose child
carries one unit with limit forest `Lam j`.  The pattern
`Φ₂ = N(0) N(3) C(3,4) N(5) G(3,4,5,6) N(6)` of the notes has fundamental sequence
`E(m) ↦ P (2 ^ m)` (by the rule for generator rows and Theorem R′, both outside Lean).

Kernel-checked here: every `P j` has a rank, namely `t (P j) < φ(2,0)`, and
`⨆ m, t (P (2 ^ m)) = φ(2,0)` (`phi20_limit`).  Also `J l 0 = ε_ (ω ^ l)` for `l ≥ ω`.
-/

namespace LogicUnity.TrackA

open Ordinal Order U

theorem two_lt_omega : (2 : Ordinal.{0}) < ω := by
  exact_mod_cast natCast_lt_omega0 2

/-- From index 2 on, the hierarchy does not see whether it starts at `0` or at `ε₀`. -/
theorem J_zero_eq : ∀ l : Ordinal.{0}, 2 ≤ l → J l 0 = J l (ε_ 0) := by
  intro l
  induction l using Ordinal.limitRecOn with
  | zero =>
    intro h
    exact absurd h (not_le.2 (by norm_num))
  | add_one l ih =>
    intro h
    rw [J_add_one, J_add_one]
    have h1 : 1 ≤ l := by
      have h2 : (2 : Ordinal.{0}) = 1 + 1 := by norm_num
      rw [h2] at h
      exact Order.lt_add_one_iff.1 (lt_of_lt_of_le (lt_add_one 1) h)
    rcases h1.lt_or_eq with h1 | h1
    · -- 2 ≤ l
      have h2 : (2 : Ordinal.{0}) ≤ l := by
        have h2 : (2 : Ordinal.{0}) = 1 + 1 := by norm_num
        rw [h2]; exact Order.add_one_le_of_lt h1
      have e := ih h2
      have key : ∀ n : ℕ, (J l)^[n + 1] 0 = (J l)^[n + 1] (ε_ 0) := fun n => by
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e]
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro n
        cases n with
        | zero => exact zero_le
        | succ n => rw [key n]; exact Ordinal.le_iSup (fun n : ℕ => (J l)^[n] (ε_ 0)) (n + 1)
      · apply Ordinal.iSup_le
        intro n
        cases n with
        | zero =>
          have : ε_ 0 ≤ (J l)^[1] 0 := by
            rw [Function.iterate_one, e]; exact (lt_J l _).le
          exact this.trans (Ordinal.le_iSup (fun n : ℕ => (J l)^[n] 0) 1)
        | succ n => rw [← key n]; exact Ordinal.le_iSup (fun n : ℕ => (J l)^[n] 0) (n + 1)
    · -- l = 1
      subst h1
      have key : ∀ n : ℕ, (J 1)^[n] (ε_ 0) = (J 1)^[n + 1] 0 := fun n => by
        rw [Function.iterate_succ_apply, J_one_zero]
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro n
        refine le_trans ?_ (Ordinal.le_iSup (fun n : ℕ => (J 1)^[n] (ε_ 0)) n)
        rw [key n]
        exact J_iter_mono 1 0 (Nat.le_succ n)
      · apply Ordinal.iSup_le
        intro n
        rw [key n]
        exact Ordinal.le_iSup (fun n : ℕ => (J 1)^[n] 0) (n + 1)
  | limit l hl ih =>
    intro _
    have h2l : (2 : Ordinal.{0}) < l := lt_of_lt_of_le two_lt_omega (omega0_le_of_isSuccLimit hl)
    rw [J_limit hl, J_limit hl]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro μ
      rcases le_or_gt 2 μ.1 with h | h
      · rw [ih μ.1 μ.2 h]
        exact Ordinal.le_iSup (fun ν : Set.Iio l => J ν.1 (ε_ 0)) μ
      · calc J μ.1 0 ≤ J 2 0 := J_mono 0 h.le
          _ = J 2 (ε_ 0) := ih 2 h2l le_rfl
          _ ≤ _ := Ordinal.le_iSup (fun ν : Set.Iio l => J ν.1 (ε_ 0)) ⟨2, h2l⟩
    · apply Ordinal.iSup_le
      intro μ
      rcases le_or_gt 2 μ.1 with h | h
      · rw [← ih μ.1 μ.2 h]
        exact Ordinal.le_iSup (fun ν : Set.Iio l => J ν.1 0) μ
      · calc J μ.1 (ε_ 0) ≤ J 2 (ε_ 0) := J_mono _ h.le
          _ = J 2 0 := (ih 2 h2l le_rfl).symm
          _ ≤ _ := Ordinal.le_iSup (fun ν : Set.Iio l => J ν.1 0) ⟨2, h2l⟩

/-- Closed form at `0` for infinite index. -/
theorem J_zero_of_omega_le {l : Ordinal.{0}} (h : ω ≤ l) : J l 0 = ε_ (ω ^ l) := by
  rw [J_zero_eq l (two_lt_omega.le.trans h)]
  have := J_eps l 0
  rwa [one_add_of_omega0_le h, zero_add] at this

/-- `j` steps of: add a limit row that carries a unit whose limit forest is a copy of the
limit forest so far. -/
def Lam : ℕ → U
  | 0 => .nil
  | j + 1 => .child (Lam j) (.unit .nil (Lam j))

/-- Root, child, and on the child one unit with limit forest `Lam j`. -/
def P (j : ℕ) : U := .child .nil (.child .nil (.unit .nil (Lam j)))

theorem t_Lam_succ (j : ℕ) : t (Lam (j + 1)) = t (Lam j) + ω ^ J (t (Lam j)) 0 := by
  simp [Lam, t]

theorem t_P (j : ℕ) : t (P j) = ω ^ ω ^ J (t (Lam j)) 0 := by
  simp [P, t]

theorem Lam_mono : Monotone fun j => t (Lam j) :=
  monotone_nat_of_le_succ fun j => by
    show t (Lam j) ≤ t (Lam (j + 1))
    rw [t_Lam_succ]; exact le_self_add

theorem omega_le_Lam (j : ℕ) : ω ≤ t (Lam (j + 1)) := by
  rw [t_Lam_succ]
  have h1 : (1 : Ordinal.{0}) ≤ J (t (Lam j)) 0 := Order.one_le_iff_pos.2 (lt_J _ 0)
  have h2 : (ω : Ordinal.{0}) ≤ ω ^ J (t (Lam j)) 0 := by
    have := opow_le_opow_right omega0_pos h1
    simpa using this
  exact h2.trans le_add_self

theorem eps_Lam_le (j : ℕ) : ε_ (t (Lam (j + 1))) ≤ t (Lam (j + 2)) := by
  rw [t_Lam_succ (j + 1), J_zero_of_omega_le (omega_le_Lam j)]
  calc ε_ (t (Lam (j + 1))) ≤ ε_ (ω ^ t (Lam (j + 1))) := eps_mono (right_le_opow _ one_lt_omega0)
    _ ≤ ω ^ ε_ (ω ^ t (Lam (j + 1))) := right_le_opow _ one_lt_omega0
    _ ≤ _ := le_add_self

/-- The limit forests exhaust `φ(2,0)`. -/
theorem iSup_Lam : ⨆ j, t (Lam j) = phi20 := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun j => (t_lt_phi20 _).le
  · set σ := ⨆ j, t (Lam j) with hσ
    have hsup : ε_ (⨆ j, t (Lam j)) = ⨆ j, ε_ (t (Lam j)) :=
      (isNormal_veblen 1).map_iSup Ordinal.bddAbove_of_small
    have hle : ε_ σ ≤ σ := by
      rw [hσ, hsup]
      apply Ordinal.iSup_le
      intro j
      cases j with
      | zero =>
        exact ((eps_mono (Lam_mono (Nat.zero_le 1))).trans (eps_Lam_le 0)).trans
          (Ordinal.le_iSup (fun j => t (Lam j)) 2)
      | succ j => exact (eps_Lam_le j).trans (Ordinal.le_iSup (fun j => t (Lam j)) (j + 2))
    have hfix : veblen 1 σ = σ := le_antisymm hle (right_le_veblen 1 σ)
    have hmem : σ ∈ Set.range (veblen 2) := (mem_range_veblen two_ne_zero).2 (fun b hb => by
      have h2 : (2 : Ordinal.{0}) = 1 + 1 := by norm_num
      rw [h2] at hb
      exact veblen_eq_self_of_le (Order.lt_add_one_iff.1 hb) hfix)
    obtain ⟨z, hz⟩ := hmem
    exact hz ▸ veblen_le_veblen_iff_right.2 zero_le

theorem Lam_le_P (j : ℕ) : t (Lam j) ≤ t (P j) := by
  cases j with
  | zero => simp [Lam, t]
  | succ j =>
    rw [t_P, J_zero_of_omega_le (omega_le_Lam j)]
    calc t (Lam (j + 1)) ≤ ω ^ t (Lam (j + 1)) := right_le_opow _ one_lt_omega0
      _ ≤ ε_ (ω ^ t (Lam (j + 1))) := right_le_veblen 1 _
      _ ≤ ω ^ ε_ (ω ^ t (Lam (j + 1))) := right_le_opow _ one_lt_omega0
      _ ≤ ω ^ ω ^ ε_ (ω ^ t (Lam (j + 1))) := right_le_opow _ one_lt_omega0

theorem P_mono : Monotone fun j => t (P j) := fun j k h => by
  show t (P j) ≤ t (P k)
  rw [t_P, t_P]
  exact opow_le_opow_right omega0_pos (opow_le_opow_right omega0_pos (J_mono 0 (Lam_mono h)))

theorem iSup_P : ⨆ j, t (P j) = phi20 := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun j => (t_lt_phi20 _).le
  · rw [← iSup_Lam]
    exact Ordinal.iSup_le fun j => (Lam_le_P j).trans (Ordinal.le_iSup (fun j => t (P j)) j)

/-- **`φ(2,0)` is the limit of the fundamental sequence `P (2 ^ m)`**: each term is a unit
forest with rank `t (P (2 ^ m))` below `φ(2,0)`, the ranks increase, and their supremum is
`φ(2,0)`. -/
theorem phi20_limit :
    (∀ m : ℕ, HasRankU (P (2 ^ m)) (t (P (2 ^ m)))) ∧
    (∀ m : ℕ, t (P (2 ^ m)) < phi20) ∧
    (Monotone fun m : ℕ => t (P (2 ^ m))) ∧
    ⨆ m : ℕ, t (P (2 ^ m)) = phi20 := by
  refine ⟨fun m => theorem_J _, fun m => t_lt_phi20 _, fun a b h => P_mono (Nat.pow_le_pow_right (by norm_num) h), ?_⟩
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => (t_lt_phi20 _).le
  · rw [← iSup_P]
    exact Ordinal.iSup_le fun j =>
      (P_mono (Nat.lt_two_pow_self).le).trans (Ordinal.le_iSup (fun m => t (P (2 ^ m))) j)

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.J_zero_of_omega_le
#print axioms LogicUnity.TrackA.phi20_limit
