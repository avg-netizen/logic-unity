import LogicUnity.CrossRepo.RnBeyondCoreOmegaFork

/-!
# RnBeyondCoreOmegaMulTwo: Beyond-Core Post-`P₃` `<₂`-Forks at `coreBound · ω^(ω + n)`, Global `ShiftWall` Induction, and Pure-`R₃` Transfer Past `coreBound · ω^(ω · 2)` (II-7)

Continuing A-R1095 (`RnBeyondCoreOmegaFork`, Component 3 & Lineages II-7), this file establishes
unconditionally in pure `R₂` (`presents (· ≤ 2) false rows`) the complete structure of all levels
`Lω n := coreBound * ω ^ (ω + n)` (`n : ℕ`) and transfers the resulting bounds and configurations
to every pure `R₃` presentation (`presents (· ≤ 3) false R`):

1. **Base `n = 0` (`Wω := Mw + 1`):**
   - `Lw_not_rowTwo_above_Mw`: `∀ z > Mw, ¬ rows 2 Lw z` (closing A-R1095's global `<₂`-target
     classification of `Lw = coreBound * ω ^ ω`).
   - `Tω_shiftWall_zero`: `ShiftWall rows (Mw + 1)`.
2. **Inductive stage `Stage rows n` for all `n : ℕ`:**
   - `Lω n := coreBound * ω ^ (ω + n)` has full `<₁`-reach (`∀ y ≥ Lω n, rows 1 (Lω n) y`).
   - `Bω n (k + 1) := Lω n + coreBound * (k + 1)` (`k : ℕ`): `ω`-branch `<₂`-fork from `Lω n`,
     each `<₁`-isolated with unique proper `<₂`-predecessor `Lω n` and translated `(0, coreBound)`
     open blocks.
   - `Mω n := Lω n + coreBound * ω`: limit `<₂`-target with unique proper `<₂`-predecessor `Lω n`
     and sharp `P₃` (`rows 1 (Mω n) (Mω n + 1)` and `∀ z > Mω n + 1, ¬ rows 1 (Mω n) z`).
   - `Pω n (j + 1) := Lω n + coreBound * (ω + (j + 1))` (`j : Fin n`): **exactly `n` post-`P₃`
     `<₂`-targets** of `Lω n` strictly above `Mω n + 1` (each `<₁`-isolated with unique proper
     `<₂`-predecessor `Lω n` and translated `(0, coreBound)` open blocks). At `n = 1`, `Pω 1 1`
     gives the first beyond-core `<₂`-reentry past a `P₃`:
     `Lω 1 <₂ Mω 1 <₁ Mω 1 + 1 < Pω 1 1` and `Lω 1 <₂ Pω 1 1`.
   - `Lω_rowTwo_targets_iff`: global classification of all proper `<₂`-targets of `Lω n` in `Ord`.
   - `Tω_shiftWall`: global `ShiftWall` at `Tω n` (`Tω 0 = Mω 0 + 1`, `Tω (n + 1) = Pω (n + 1) (n + 1)`),
     with `Tω n * ω = Lω (n + 1)`.
3. **Supremum `coreBound * ω ^ (ω * 2)` and Pure-`R₃` transfer (II-7):**
   - `coreBound_mul_omega_pow_omega_mul_two_lt_of_cofinal_rowTwo`
   - `coreBound_mul_omega_pow_omega_mul_two_lt_third_source`
   - `agreement_through_coreBound_mul_omega_pow_omega_mul_two`
   - `post_P3_reentry_in_R3`
-/

namespace LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open Alexander313.Wilken.PureRelations (R1_iff_finiteReflection R2_of_finiteExtensionReflection
  PreservesPattern)
open LogicUnity.CrossRepo.R3FirstReduct
open LogicUnity.CrossRepo.R3FirstLaws (rowTwo_closed)
open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents third_source_ge_of_pureR2)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le rows_refl rows2_rows1
  not_rows1_succ)
open LogicUnity.CrossRepo.RnAnFamily (rows1_between)
open LogicUnity.CrossRepo.RnBeyondCore (coreBound_pos coreBound_min1_of
  coreBound_rowOne_all not_rowTwo_from_coreBound)
open LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega (ShiftWall shift_of_const_on
  exists_mul_nat_lt_of_lt_mul_omega exists_block_of_lt_mul_omega mul_nat_lt_mul_omega
  L T L_zero T_zero L_succ_eq T_succ_eq coreBound_le_T T_pos L_pos
  T_mul_omega_eq_L_succ T_lt_L_succ T_strictMono L_lt_mul_omega_pow_omega
  T_lt_mul_omega_pow_omega exists_T_gt_of_lt_omega_pow_omega T_eq_L_add
  T_shiftWall T_shift L_rowOne_all L_rowTwo_targets_iff L_rowTwo_branch
  L_target_unique_pred L_target_not_rowOne)
open LogicUnity.CrossRepo.RnBeyondCoreOmegaFork (Lw B Mw Lw_pos B_zero B_succ B_eq_mul
  Mw_eq_mul B_strictMono Lw_le_B B_lt_Mw Lw_lt_Mw Mw_isSuccLimit exists_B_gt_of_lt_Mw
  L_block_shift Lw_const_lt Lw_no_rowTwo_crossing Lw_rowOne_all noShort_above_Lw
  Lw_rowTwo_B B_succ_unique_pred B_succ_not_rowOne B_block_shift
  Lw_rowTwo_Mw Lw_targets_le_Mw not_rowOne_of_lt_Mw Mw_unique_pred
  Mw_rowOne_succ Mw_not_rowOne_above_succ Mw_add_one_lt_of_cofinal_rowTwo)
open scoped Ordinal

variable {rows : Rows}

/-! ### 0. Definitions and ordinal arithmetic -/

/-- Level `n` beyond `ω^ω`: `Lω n := coreBound * ω ^ (ω + n)`. -/
noncomputable def Lω (n : ℕ) : Ord := coreBound * ω ^ (ω + (n : Ord))

/-- The `k`-th pre-limit fork boundary at level `n`: `Bω n k := Lω n + coreBound * k`. -/
noncomputable def Bω (n k : ℕ) : Ord := Lω n + coreBound * (k : Ord)

/-- The limit `<₂`-target at level `n`: `Mω n := Lω n + coreBound * ω`. -/
noncomputable def Mω (n : ℕ) : Ord := Lω n + coreBound * ω

/-- Post-`P₃` boundaries at level `n`: `Pω n 0 = Mω n + 1`, `Pω n (j + 1) = Lω n + coreBound * (ω + (j + 1))`. -/
noncomputable def Pω (n : ℕ) : ℕ → Ord
  | 0 => Mω n + 1
  | j + 1 => Lω n + coreBound * (ω + ((j + 1 : ℕ) : Ord))

/-- The global `ShiftWall` at level `n`: `Tω n := Pω n n`. -/
noncomputable def Tω (n : ℕ) : Ord := Pω n n

theorem coreBound_isSuccLimit : Order.IsSuccLimit coreBound := by
  refine ⟨not_isMin_iff.2 ⟨0, coreBound_pos⟩, fun b hb => ?_⟩
  have heq : coreBound = b + 1 := by
    rw [← Order.succ_eq_add_one]
    exact (hb.succ_eq).symm
  have h1 : S2 1 coreBound (coreBound + 1) := coreBound_rowOne_all S2_presents (lt_add_one _).le
  rw [heq] at h1
  exact not_rows1_succ S2_presents (lt_add_one _) h1

theorem omega0_le_coreBound : (ω : Ord) ≤ coreBound :=
  Ordinal.omega0_le_of_isSuccLimit coreBound_isSuccLimit

theorem one_add_coreBound : (1 : Ord) + coreBound = coreBound :=
  Ordinal.one_add_of_omega0_le omega0_le_coreBound

theorem Lω_zero : Lω 0 = Lw := by simp [Lω, Lw]

theorem Bω_zero_n (k : ℕ) : Bω 0 k = B k := by simp [Bω, B, Lω_zero]

theorem Mω_zero : Mω 0 = Mw := by simp [Mω, Mw, Lω_zero]

theorem Tω_zero : Tω 0 = Mw + 1 := by simp [Tω, Pω, Mω_zero]

theorem Bω_zero (n : ℕ) : Bω n 0 = Lω n := by simp [Bω]

theorem Bω_succ (n k : ℕ) : Bω n (k + 1) = Bω n k + coreBound := by
  simp only [Bω, Nat.cast_succ, mul_add_one, add_assoc]

theorem Bω_strictMono (n : ℕ) : StrictMono (Bω n) := fun _ _ h =>
  (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_left (Nat.cast_lt.2 h) coreBound_pos)

theorem Lω_le_Bω (n k : ℕ) : Lω n ≤ Bω n k := le_self_add

theorem Bω_lt_Mω (n k : ℕ) : Bω n k < Mω n :=
  (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_left (natCast_lt_omega0 k) coreBound_pos)

theorem Lω_lt_Mω (n : ℕ) : Lω n < Mω n := by rw [← Bω_zero]; exact Bω_lt_Mω n 0

theorem Pω_zero (n : ℕ) : Pω n 0 = Mω n + 1 := rfl

theorem Pω_succ (n j : ℕ) : Pω n (j + 1) = Pω n j + coreBound := by
  cases j with
  | zero =>
    simp only [Pω, Mω, Nat.zero_add, Nat.cast_one]
    rw [add_assoc, add_assoc, one_add_coreBound, mul_add_one]
  | succ j =>
    simp only [Pω]
    rw [Nat.cast_succ, ← add_assoc (ω : Ord) ((j + 1 : ℕ) : Ord) 1, mul_add_one, ← add_assoc]

theorem Pω_strictMono (n : ℕ) : StrictMono (Pω n) :=
  strictMono_nat_of_lt_succ fun j => by rw [Pω_succ]; exact lt_add_of_pos_right _ coreBound_pos

theorem Mω_lt_Pω (n j : ℕ) : Mω n < Pω n j :=
  (lt_add_one (Mω n)).trans_le (Pω_strictMono n |>.monotone (Nat.zero_le j))

theorem Lω_lt_Tω (n : ℕ) : Lω n < Tω n :=
  (Lω_lt_Mω n).trans (Mω_lt_Pω n n)

theorem Lω_pos (n : ℕ) : (0 : Ord) < Lω n :=
  mul_pos coreBound_pos (opow_pos _ omega0_pos)

theorem Tω_pos (n : ℕ) : (0 : Ord) < Tω n := (Lω_pos n).trans (Lω_lt_Tω n)

theorem Lω_mul_omega (n : ℕ) : Lω n * ω = Lω (n + 1) := by
  simp only [Lω, mul_assoc, ← opow_add_one, Nat.cast_succ, add_assoc]

private theorem mul_two_ord (x : Ord) : x * 2 = x + x := by
  rw [show (2 : Ord) = 1 + 1 from one_add_one_eq_two.symm, mul_add, mul_one]

theorem Tω_lt_Lω_mul_two (n : ℕ) : Tω n < Lω n * 2 := by
  have hpow : (ω : Ord) + ((n + 1 : ℕ) : Ord) < ω ^ (ω + (n : Ord)) := by
    have h1 : (ω : Ord) + ((n + 1 : ℕ) : Ord) < ω * 2 := by
      rw [mul_two_ord]
      exact (add_lt_add_iff_left _).2 (natCast_lt_omega0 (n + 1))
    have h2 : (ω : Ord) * 2 < ω ^ ω := by
      have hsq : (ω : Ord) * 2 < ω ^ (2 : Ord) := by
        rw [show (2 : Ord) = 1 + 1 from one_add_one_eq_two.symm, opow_add_one, opow_one]
        exact mul_lt_mul_of_pos_left (by norm_cast; exact natCast_lt_omega0 2) omega0_pos
      exact hsq.trans ((isNormal_opow one_lt_omega0).strictMono (by norm_cast; exact natCast_lt_omega0 2))
    exact (h1.trans h2).trans_le ((isNormal_opow one_lt_omega0).monotone le_self_add)
  have hle : Tω n < Lω n + coreBound * (ω + ((n + 1 : ℕ) : Ord)) := by
    cases n with
    | zero =>
      simp only [Tω, Pω, Mω, Nat.zero_add, Nat.cast_one]
      rw [mul_add_one, ← add_assoc]
      exact (add_lt_add_iff_left _).2 (one_lt_omega0.trans_le omega0_le_coreBound)
    | succ n =>
      simp only [Tω, Pω]
      exact (add_lt_add_iff_left _).2
        (mul_lt_mul_of_pos_left ((add_lt_add_iff_left _).2 (Nat.cast_lt.2 (Nat.lt_succ_self _))) coreBound_pos)
  calc Tω n < Lω n + coreBound * (ω + ((n + 1 : ℕ) : Ord)) := hle
    _ < Lω n + Lω n := (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_left hpow coreBound_pos)
    _ = Lω n * 2 := (mul_two_ord _).symm

theorem Tω_mul_omega_eq_Lω_succ (n : ℕ) : Tω n * ω = Lω (n + 1) := by
  have h2ω : (2 : Ord) * ω = ω := by
    apply le_antisymm
    · have hmul : (2 : Ord) * ω = ⨆ k : ℕ, (2 : Ord) * (k : Ord) := by simp
      rw [hmul]
      refine Ordinal.iSup_le fun k => ?_
      exact (show (2 : Ord) * (k : Ord) = ((2 * k : ℕ) : Ord) by norm_cast) ▸ (natCast_lt_omega0 _).le
    · calc (ω : Ord) = 1 * ω := (one_mul _).symm
        _ ≤ 2 * ω := mul_le_mul_of_nonneg_right (by norm_num) zero_le
  apply le_antisymm
  · calc Tω n * ω ≤ (Lω n * 2) * ω := mul_le_mul_of_nonneg_right (Tω_lt_Lω_mul_two n).le zero_le
      _ = Lω n * (2 * ω) := mul_assoc _ _ _
      _ = Lω n * ω := by rw [h2ω]
      _ = Lω (n + 1) := Lω_mul_omega n
  · rw [← Lω_mul_omega n]
    exact mul_le_mul_of_nonneg_right (Lω_lt_Tω n).le zero_le

theorem Tω_lt_Lω_succ (n : ℕ) : Tω n < Lω (n + 1) := by
  rw [← Tω_mul_omega_eq_Lω_succ n]
  exact mul_lt_mul_of_pos_left one_lt_omega0 (Tω_pos n) |> fun h => by simpa using h

theorem Lω_strictMono : StrictMono Lω :=
  strictMono_nat_of_lt_succ fun n => (Lω_lt_Tω n).trans (Tω_lt_Lω_succ n)

theorem Tω_strictMono : StrictMono Tω :=
  strictMono_nat_of_lt_succ fun n => (Tω_lt_Lω_succ n).trans (Lω_lt_Tω (n + 1))

theorem Lω_lt_mul_omega_pow_omega_mul_two (n : ℕ) : Lω n < coreBound * ω ^ (ω * 2) := by
  apply mul_lt_mul_of_pos_left _ coreBound_pos
  apply (isNormal_opow one_lt_omega0).strictMono
  rw [mul_two_ord]
  exact (add_lt_add_iff_left _).2 (natCast_lt_omega0 n)

theorem Tω_lt_mul_omega_pow_omega_mul_two (n : ℕ) : Tω n < coreBound * ω ^ (ω * 2) :=
  (Tω_lt_Lω_succ n).trans (Lω_lt_mul_omega_pow_omega_mul_two (n + 1))

theorem exists_Lω_gt_of_lt_omega_mul_two {x : Ord} (hx : x < coreBound * ω ^ (ω * 2)) :
    ∃ n : ℕ, x < Lω n := by
  have hsup : coreBound * ω ^ (ω * 2) = ⨆ n : ℕ, Lω n := by
    have hmul2 : (ω : Ord) * 2 = ⨆ n : ℕ, (ω + (n : Ord)) := by
      have hωsup : (ω : Ord) = ⨆ n : ℕ, (n : Ord) := by simp
      rw [mul_two_ord]
      conv_lhs => rhs; rw [hωsup]
      exact (isNormal_add_right ω).map_iSup
        (Ordinal.bddAbove_of_small (s := Set.range fun n : ℕ => (n : Ord)))
    have hpow : (ω : Ord) ^ (ω * 2) = ⨆ n : ℕ, ω ^ (ω + (n : Ord)) := by
      rw [hmul2]
      exact (isNormal_opow one_lt_omega0).map_iSup
        (Ordinal.bddAbove_of_small (s := Set.range fun n : ℕ => ω + (n : Ord)))
    calc coreBound * ω ^ (ω * 2)
        = coreBound * ⨆ n : ℕ, ω ^ (ω + (n : Ord)) := by rw [hpow]
      _ = ⨆ n : ℕ, coreBound * ω ^ (ω + (n : Ord)) :=
          (isNormal_mul_right coreBound_pos).map_iSup
            (Ordinal.bddAbove_of_small (s := Set.range fun n : ℕ => ω ^ (ω + (n : Ord))))
  rw [hsup, Ordinal.lt_iSup_iff] at hx
  exact hx

theorem exists_Bω_gt_of_lt_Mω (n : ℕ) {x : Ord} (hx : x < Mω n) :
    ∃ k : ℕ, x < Bω n k := by
  have hsup : Mω n = ⨆ k : ℕ, Bω n k := by
    have hmul : coreBound * ω = ⨆ k : ℕ, coreBound * (k : Ord) := by simp
    simp only [Mω, Bω, hmul]
    exact (isNormal_add_right (Lω n)).map_iSup
      (Ordinal.bddAbove_of_small (s := Set.range fun k : ℕ => coreBound * (k : Ord)))
  rwa [hsup, Ordinal.lt_iSup_iff] at hx

theorem Mω_isSuccLimit (n : ℕ) : Order.IsSuccLimit (Mω n) := by
  rw [Mω]
  exact isSuccLimit_add (Lω n) (isSuccLimit_mul_right coreBound_pos isSuccLimit_omega0)

theorem coreBound_le_Tω (n : ℕ) : coreBound ≤ Tω n := by
  have h1 : coreBound ≤ Lw := by
    rw [Lw]; exact Ordinal.le_mul_left coreBound (opow_pos _ omega0_pos)
  exact h1.trans ((Lω_zero ▸ Lω_strictMono.monotone (Nat.zero_le n)).trans (Lω_lt_Tω n).le)

/-- Base of the `j`-th post-`P₃` open `(0, coreBound)` block: `Pω n j` (`Mω n + 1` for `j = 0`). -/
noncomputable def Pbase (n j : ℕ) : Ord := Pω n j

@[simp] theorem Pbase_zero (n : ℕ) : Pbase n 0 = Mω n + 1 := rfl
@[simp] theorem Pbase_succ (n j : ℕ) : Pbase n (j + 1) = Pω n (j + 1) := rfl

theorem Pbase_add_coreBound (n j : ℕ) : Pbase n j + coreBound = Pω n (j + 1) :=
  (Pω_succ n j).symm

theorem Pbase_le_Pω (n j : ℕ) : Pbase n j ≤ Pω n (j + 1) := by
  rw [← Pbase_add_coreBound]; exact le_self_add

theorem Lω_lt_Pbase (n j : ℕ) : Lω n < Pbase n j := by
  cases j with
  | zero => exact (Lω_lt_Mω n).trans (lt_add_one _)
  | succ j => exact (Lω_lt_Mω n).trans (Mω_lt_Pω n (j + 1))

theorem Mω_add_one_le_Pbase (n j : ℕ) : Mω n + 1 ≤ Pbase n j := by
  change Pω n 0 ≤ Pω n j
  exact (Pω_strictMono n).monotone (Nat.zero_le j)

theorem Lω_add_Tω_sub_Lω (n j : ℕ) : Lω n + (Tω j - Lω j) = Pbase n j := by
  cases j with
  | zero =>
    have hT0 : Tω 0 = Lω 0 + (coreBound * ω + 1) := by rw [Tω, Pω, Mω, add_assoc]
    rw [hT0, Ordinal.add_sub_cancel, Pbase_zero, Mω, add_assoc]
  | succ j =>
    have hTj : Tω (j + 1) = Lω (j + 1) + coreBound * (ω + ((j + 1 : ℕ) : Ord)) := rfl
    rw [hTj, Ordinal.add_sub_cancel, Pbase_succ, Pω]

/-! ### 1. Generic helpers and Base Case `n = 0` (`ShiftWall rows (Mw + 1)`) -/

private theorem preservesPattern_of_lt (hR : presents (· ≤ 2) false rows)
    {F : Finset Ord} {f : Ord → Ord}
    (h : ∀ x ∈ F, ∀ y ∈ F, x < y →
      f x < f y ∧
      (rows 1 (f x) (f y) ↔ rows 1 x y) ∧
      (rows 2 (f x) (f y) ↔ rows 2 x y)) :
    PreservesPattern F f := by
  have hlt : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y := fun x hx y hy hxy => (h x hx y hy hxy).1
  have hlt_iff : ∀ x ∈ F, ∀ y ∈ F, f x < f y ↔ x < y := fun x hx y hy =>
    ⟨fun hfy => lt_of_not_ge fun hyx => by
      rcases hyx.eq_or_lt with rfl | hyx'
      · exact lt_irrefl _ hfy
      · exact (hlt y hy x hx hyx').asymm hfy,
     hlt x hx y hy⟩
  have heq_iff : ∀ x ∈ F, ∀ y ∈ F, f x = f y ↔ x = y := fun x hx y hy =>
    ⟨fun hfeq => le_antisymm
      (le_of_not_gt fun hyx => (hlt y hy x hx hyx).ne hfeq.symm)
      (le_of_not_gt fun hxy => (hlt x hx y hy hxy).ne hfeq),
     fun heq => by rw [heq]⟩
  have h1 : ∀ x ∈ F, ∀ y ∈ F,
      Alexander313.Wilken.PureRelations.R1 (f x) (f y) ↔
      Alexander313.Wilken.PureRelations.R1 x y := fun x hx y hy => by
    rw [← (RnWilken313.agree hR).1]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (h x hx y hy hxy).2.1
    · exact iff_of_true (rows_refl hR one_pos (by decide) _) (rows_refl hR one_pos (by decide) _)
    · exact iff_of_false
        (fun hr => (hlt y hy x hx hyx).not_ge (rows_le hR (by decide) hr))
        (fun hr => hyx.not_ge (rows_le hR (by decide) hr))
  have h2 : ∀ x ∈ F, ∀ y ∈ F,
      Alexander313.Wilken.PureRelations.R2 (f x) (f y) ↔
      Alexander313.Wilken.PureRelations.R2 x y := fun x hx y hy => by
    rw [← (RnWilken313.agree hR).2]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (h x hx y hy hxy).2.2
    · exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
    · exact iff_of_false
        (fun hr => (hlt y hy x hx hyx).not_ge (rows_le hR le_rfl hr))
        (fun hr => hyx.not_ge (rows_le hR le_rfl hr))
  exact ⟨heq_iff, hlt_iff, h1, h2⟩

/-- If an open block `(base, base + coreBound)` shifts to `(0, coreBound)`, no interior point
reaches `base + coreBound` or beyond in row 1. -/
private theorem no_rowOne_from_interior_core (hR : presents (· ≤ 2) false rows)
    {base u z : Ord} (hbu : base < u) (hub : u < base + coreBound) (hz : base + coreBound ≤ z)
    (hshift : ∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
      (rows 1 (base + a) (base + b) ↔ rows 1 a b) ∧ (rows 2 (base + a) (base + b) ↔ rows 2 a b)) :
    ¬ rows 1 u z := by
  intro h1
  let a := u - base
  have hua : base + a = u := Ordinal.add_sub_cancel_of_le hbu.le
  have ha0 : 0 < a := by rw [← add_lt_add_iff_left base, add_zero, hua]; exact hbu
  have haB : a < coreBound := by rw [← add_lt_add_iff_left base, hua]; exact hub
  obtain ⟨H, hHm, haH⟩ := RnUnmarkedCore313.unmarkedMaxima_cofinal_coreBound haB
  have hmem : H ∈ canonicalRange 2 := by
    rw [RnKappaIndex.canonicalRange_two_eq]; exact hHm
  have hH_lt : H < coreBound := ((RnKappaIndex.mem_canonicalRange_iff hR).1 hmem).1
  have hH_hw : HardWall rows H := ((RnKappaIndex.mem_canonicalRange_iff hR).1 hmem).2
  have haH_le : a ≤ H := haH
  have hH1_lt : H + 1 < coreBound := coreBound_isSuccLimit.add_one_lt hH_lt
  have h1' : rows 1 (base + a) (base + (H + 1)) := by
    rw [hua]
    exact rows1_between hR
      (by rw [← hua]; exact (add_le_add_iff_left base).2 (haH_le.trans (lt_add_one H).le))
      (((add_lt_add_iff_left base).2 hH1_lt).le.trans hz) h1
  have h1a : rows 1 a (H + 1) := (hshift ha0 (haH_le.trans (lt_add_one H).le) hH1_lt).1.1 h1'
  exact hH_hw a haH_le (H + 1) (lt_add_one H) h1a

/-- A `PostP3Fork rows k u` is a `P₃` configuration `u <₂ m <₁ s` together with `k` strictly
increasing `<₂`-targets of `u` strictly above `s`. For `k = 0`, this is simply a `P₃` from `u`. -/
def PostP3Fork (rows : Rows) (k : ℕ) (u : Ord) : Prop :=
  ∃ m s : Ord, u < m ∧ m < s ∧ rows 2 u m ∧ rows 1 m s ∧
    ∃ g : Fin k → Ord, StrictMono g ∧ ∀ i : Fin k, s < g i ∧ rows 2 u (g i)

private theorem no_p3_below_T (hR : presents (· ≤ 2) false rows) :
    ∀ n : ℕ, ∀ u ≤ T n, rows 1 u (T n + 1) → ¬ PostP3Fork rows 0 u
  | 0 => by
    intro u hu h1 ⟨m, s, hum, hms, h2m, h1s, _⟩
    rw [T_zero] at hu h1
    rcases hu.lt_or_eq with hlt | rfl
    · exact coreBound_min1_of hR u hlt (rows1_between hR hlt.le (lt_add_one coreBound).le h1)
    · exact not_rowTwo_from_coreBound hR hum h2m
  | n + 1 => by
    intro u hu h1 hp3
    have hL_le_T : L (n + 1) ≤ T (n + 1) := by rw [T_eq_L_add]; exact le_self_add
    rcases le_or_gt u (T n) with huT | hTu
    · exact no_p3_below_T hR n u huT
        (rows1_between hR (huT.trans (lt_add_one _).le)
          (Order.add_one_le_iff.2 ((T_strictMono (Nat.lt_succ_self n)).trans (lt_add_one _))) h1) hp3
    · rcases lt_trichotomy u (L (n + 1)) with huL | rfl | hLu
      · have huL' : u < T n * ω := by rwa [T_mul_omega_eq_L_succ n]
        obtain ⟨k, hku, huk⟩ := exists_block_of_lt_mul_omega huL'
        have hk0 : 0 < k := by
          by_contra hk
          have hk' : k = 0 := Nat.eq_zero_of_not_pos hk
          subst hk'
          simp only [zero_add, Nat.cast_one, mul_one] at huk
          exact hTu.not_ge huk.le
        rcases hku.eq_or_lt with hku_eq | hku_lt
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
          have hu_eq : T n * (j : Ord) + T n = u := by
            rw [← hku_eq, Nat.cast_succ, mul_add_one]
          have h1' : rows 1 (T n * (j : Ord) + T n) (T n * (j : Ord) + (T n + 1)) := by
            rw [← add_assoc, hu_eq]
            exact rows1_between hR (lt_add_one u).le (Order.add_one_le_iff.2 ((huL.le.trans hL_le_T).trans_lt (lt_add_one _))) h1
          have h1T : rows 1 (T n) (T n + 1) :=
            ((T_shiftWall hR n).mul_nat_shift hR j (T_pos n) (lt_add_one _).le).1.1 h1'
          rcases hp3 with ⟨m, s, hum, hms, h2m, h1s, _⟩
          have hm_gt : T n * (j : Ord) < m := (le_self_add.trans_eq hu_eq).trans_lt hum
          have hs_gt : T n * (j : Ord) < s := hm_gt.trans hms
          let m' := m - T n * (j : Ord)
          let s' := s - T n * (j : Ord)
          have hm_eq : T n * (j : Ord) + m' = m := Ordinal.add_sub_cancel_of_le hm_gt.le
          have hs_eq : T n * (j : Ord) + s' = s := Ordinal.add_sub_cancel_of_le hs_gt.le
          have hTm' : T n < m' := by rw [← add_lt_add_iff_left (T n * (j : Ord)), hu_eq, hm_eq]; exact hum
          have hm's' : m' < s' := by rw [← add_lt_add_iff_left (T n * (j : Ord)), hm_eq, hs_eq]; exact hms
          have h2m' : rows 2 (T n) m' :=
            ((T_shiftWall hR n).mul_nat_shift hR j (T_pos n) hTm'.le).2.1 (by rwa [hu_eq, hm_eq])
          have h1s' : rows 1 m' s' :=
            ((T_shiftWall hR n).mul_nat_shift hR j ((T_pos n).trans hTm') hm's'.le).1.1 (by rwa [hm_eq, hs_eq])
          exact no_p3_below_T hR n (T n) le_rfl h1T ⟨m', s', hTm', hm's', h2m', h1s', Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
        · let u' := u - T n * (k : Ord)
          have hu_eq : T n * (k : Ord) + u' = u := Ordinal.add_sub_cancel_of_le hku_lt.le
          have hu'_pos : 0 < u' := by rw [← add_lt_add_iff_left (T n * (k : Ord)), add_zero, hu_eq]; exact hku_lt
          have hu'_lt : u' < T n := by
            rw [← add_lt_add_iff_left (T n * (k : Ord)), hu_eq, ← mul_add_one, ← Nat.cast_succ]; exact huk
          have hle_top : T n * (k : Ord) + (T n + 1) ≤ T (n + 1) + 1 := by
            rw [← add_assoc, ← mul_add_one, ← Nat.cast_succ]
            have hltL : T n * ((k + 1 : ℕ) : Ord) < L (n + 1) := by
              rw [← T_mul_omega_eq_L_succ n]; exact mul_nat_lt_mul_omega (T_pos n) (k + 1)
            exact Order.add_one_le_iff.2 ((hltL.le.trans hL_le_T).trans_lt (lt_add_one _))
          have h1' : rows 1 (T n * (k : Ord) + u') (T n * (k : Ord) + (T n + 1)) := by
            rw [hu_eq]
            exact rows1_between hR (huk.le.trans (by rw [← add_assoc, ← mul_add_one, ← Nat.cast_succ]; exact (lt_add_one _).le)) hle_top h1
          have h1u' : rows 1 u' (T n + 1) :=
            ((T_shiftWall hR n).mul_nat_shift hR k hu'_pos (hu'_lt.le.trans (lt_add_one _).le)).1.1 h1'
          rcases hp3 with ⟨m, s, hum, hms, h2m, h1s, _⟩
          let m' := m - T n * (k : Ord)
          let s' := s - T n * (k : Ord)
          have hm_eq : T n * (k : Ord) + m' = m := Ordinal.add_sub_cancel_of_le (hku_lt.le.trans hum.le)
          have hs_eq : T n * (k : Ord) + s' = s := Ordinal.add_sub_cancel_of_le (hku_lt.le.trans (hum.trans hms).le)
          have hu'm' : u' < m' := by rw [← add_lt_add_iff_left (T n * (k : Ord)), hu_eq, hm_eq]; exact hum
          have hm's' : m' < s' := by rw [← add_lt_add_iff_left (T n * (k : Ord)), hm_eq, hs_eq]; exact hms
          have h2m' : rows 2 u' m' :=
            ((T_shiftWall hR n).mul_nat_shift hR k hu'_pos hu'm'.le).2.1 (by rwa [hu_eq, hm_eq])
          have h1s' : rows 1 m' s' :=
            ((T_shiftWall hR n).mul_nat_shift hR k (hu'_pos.trans hu'm') hm's'.le).1.1 (by rwa [hm_eq, hs_eq])
          exact no_p3_below_T hR n u' hu'_lt.le h1u' ⟨m', s', hu'm', hm's', h2m', h1s', Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
      · rcases hp3 with ⟨m, s, hum, hms, h2m, h1s, _⟩
        obtain ⟨i, rfl⟩ := (L_rowTwo_targets_iff hR (n + 1) hum).1 h2m
        exact L_target_not_rowOne hR (n + 1) i hms h1s
      · have hT_eq : T (n + 1) = L (n + 1) + coreBound * ((n + 1 : ℕ) : Ord) := T_succ_eq n
        have hu_le' : u ≤ L (n + 1) + coreBound * ((n + 1 : ℕ) : Ord) := hT_eq ▸ hu
        have hex : ∃ i : ℕ, i < n + 1 ∧ L (n + 1) + coreBound * (i : Ord) < u ∧
            u ≤ L (n + 1) + coreBound * ((i + 1 : ℕ) : Ord) := by
          have hdiff_pos : 0 < u - L (n + 1) := by
            rw [← add_lt_add_iff_left (L (n + 1)), add_zero, Ordinal.add_sub_cancel_of_le hLu.le]; exact hLu
          have hdiff_le : u - L (n + 1) ≤ coreBound * ((n + 1 : ℕ) : Ord) := by
            rw [← add_le_add_iff_left (L (n + 1)), Ordinal.add_sub_cancel_of_le hLu.le]; exact hu_le'
          have h_ex : ∃ j : ℕ, u - L (n + 1) ≤ coreBound * (j : Ord) := ⟨n + 1, hdiff_le⟩
          let j := Nat.find h_ex
          have hj_le : u - L (n + 1) ≤ coreBound * (j : Ord) := Nat.find_spec h_ex
          have hj_pos : 0 < j := by
            by_contra hj0
            have hj' : j = 0 := Nat.eq_zero_of_not_pos hj0
            rw [hj', Nat.cast_zero, mul_zero] at hj_le
            exact hdiff_pos.not_ge hj_le
          obtain ⟨i, hi_eq⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
          have hi_lt : i < n + 1 := Nat.lt_of_succ_le (hi_eq ▸ Nat.find_min' h_ex hdiff_le)
          have hi_lt_find : i < Nat.find h_ex := by change i < j; rw [hi_eq]; exact Nat.lt_succ_self i
          have hi_gt : coreBound * (i : Ord) < u - L (n + 1) :=
            lt_of_not_ge (Nat.find_min h_ex hi_lt_find)
          refine ⟨i, hi_lt, ?_, ?_⟩
          · rw [← add_lt_add_iff_left (L (n + 1)), Ordinal.add_sub_cancel_of_le hLu.le] at hi_gt; exact hi_gt
          · rw [hi_eq] at hj_le
            rw [← add_le_add_iff_left (L (n + 1)), Ordinal.add_sub_cancel_of_le hLu.le] at hj_le; exact hj_le
        obtain ⟨i, hi, hlo, hhi⟩ := hex
        rcases hhi.eq_or_lt with rfl | hhi_lt
        · have heq_target : L (n + 1) + coreBound * ((i + 1 : ℕ) : Ord) =
              coreBound * (ω ^ ((n + 1 : ℕ) : Ord) + ((i + 1 : ℕ) : Ord)) := by
            simp only [L, mul_add]
          rw [heq_target] at hu h1
          exact L_target_not_rowOne hR (n + 1) ⟨i, hi⟩ (hu.trans_lt (lt_add_one _)) h1
        · have htop_eq : L (n + 1) + coreBound * ((i + 1 : ℕ) : Ord) =
              (L (n + 1) + coreBound * (i : Ord)) + coreBound := by
            rw [Nat.cast_succ, mul_add_one, add_assoc]
          have htop_le : (L (n + 1) + coreBound * (i : Ord)) + coreBound ≤ T (n + 1) + 1 := by
            rw [← htop_eq, T_succ_eq]
            exact ((add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) coreBound_pos.le)).trans
              (lt_add_one _).le
          exact no_rowOne_from_interior_core hR hlo (htop_eq ▸ hhi_lt) htop_le
            (fun ha hab hb => L_block_shift hR (n + 1) ⟨i, hi⟩ ha hab hb) h1

private theorem no_p3_below_Lw (hR : presents (· ≤ 2) false rows) {u : Ord}
    (hu : u < Lw) (h1 : rows 1 u Lw) : ¬ PostP3Fork rows 0 u := by
  obtain ⟨n, hn⟩ := exists_T_gt_of_lt_omega_pow_omega hu
  have h1' : rows 1 u (T n + 1) :=
    rows1_between hR (hn.le.trans (lt_add_one _).le)
      (Order.add_one_le_iff.2 (T_lt_mul_omega_pow_omega n)) h1
  exact no_p3_below_T hR n u hn.le h1'

/-- **Global `<₂`-target upper bound for `Lw`:** `Lw = coreBound * ω ^ ω` has no `<₂`-target
strictly above `Mw = coreBound * (ω ^ ω + ω)` in all of `Ord`. -/
theorem Lw_not_rowTwo_above_Mw (hR : presents (· ≤ 2) false rows) {z : Ord} (hz : Mw < z) :
    ¬ rows 2 Lw z := by
  intro h2
  have h2w : Alexander313.Wilken.PureRelations.R2 Lw z := by
    rwa [← (RnWilken313.agree hR).2]
  rcases (Order.add_one_le_iff.2 hz).eq_or_lt with rfl | hz'
  · let F : Finset Ord := {Lw, Mw}
    have hF : ∀ x ∈ F, x < Mw + 1 := by
      intro x hx
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Lw_lt_Mw.trans (lt_add_one Mw)
      · exact lt_add_one Mw
    obtain ⟨f, hf_cov, hf_link⟩ := RnSignedCovering313.linked h2w F hF
    have hL_in : Lw ∈ F := by simp [F]
    have hM_in : Mw ∈ F := by simp [F]
    have hfL_lt : f Lw < Lw := hf_cov.1 _ hL_in
    have hfL_lt_M : f Lw < f Mw := hf_cov.2.2.1 _ hL_in _ hM_in Lw_lt_Mw
    have hfM_lt : f Mw < Lw := hf_cov.1 _ hM_in
    have h1L : rows 1 (f Lw) Lw := by
      rw [(RnWilken313.agree hR).1]
      exact hf_link _ hL_in le_rfl (by rw [← (RnWilken313.agree hR).1]; exact Lw_rowOne_all hR (Lw_lt_Mw.trans (lt_add_one _)).le)
    have h1M : rows 1 (f Mw) Lw := by
      rw [(RnWilken313.agree hR).1]
      exact hf_link _ hM_in Lw_lt_Mw.le (by rw [← (RnWilken313.agree hR).1]; exact Mw_rowOne_succ hR)
    have h2LM : rows 2 (f Lw) (f Mw) := by
      rw [(RnWilken313.agree hR).2]
      exact hf_cov.2.2.2.2 _ hL_in _ hM_in (by rw [← (RnWilken313.agree hR).2]; exact Lw_rowTwo_Mw hR)
    exact no_p3_below_Lw hR hfL_lt h1L
      ⟨f Mw, Lw, hfL_lt_M, hfM_lt, h2LM, h1M, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · let F : Finset Ord := {Lw, Mw, Mw + 1}
    have hF : ∀ x ∈ F, x < z := by
      intro x hx
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (Lw_lt_Mw.trans (lt_add_one Mw)).trans hz'
      · exact (lt_add_one Mw).trans hz'
      · exact hz'
    obtain ⟨f, hf_cov, hf_link⟩ := RnSignedCovering313.linked h2w F hF
    have hL_in : Lw ∈ F := by simp [F]
    have hM_in : Mw ∈ F := by simp [F]
    have hS_in : Mw + 1 ∈ F := by simp [F]
    have hfL_lt : f Lw < Lw := hf_cov.1 _ hL_in
    have hfL_lt_M : f Lw < f Mw := hf_cov.2.2.1 _ hL_in _ hM_in Lw_lt_Mw
    have hfM_lt_S : f Mw < f (Mw + 1) := hf_cov.2.2.1 _ hM_in _ hS_in (lt_add_one Mw)
    have h1L : rows 1 (f Lw) Lw := by
      rw [(RnWilken313.agree hR).1]
      exact hf_link _ hL_in le_rfl (by rw [← (RnWilken313.agree hR).1]; exact Lw_rowOne_all hR (Lw_lt_Mw.trans hz).le)
    have h2LM : rows 2 (f Lw) (f Mw) := by
      rw [(RnWilken313.agree hR).2]
      exact hf_cov.2.2.2.2 _ hL_in _ hM_in (by rw [← (RnWilken313.agree hR).2]; exact Lw_rowTwo_Mw hR)
    have h1MS : rows 1 (f Mw) (f (Mw + 1)) := by
      rw [(RnWilken313.agree hR).1]
      exact hf_cov.2.2.2.1 _ hM_in _ hS_in (by rw [← (RnWilken313.agree hR).1]; exact Mw_rowOne_succ hR)
    exact no_p3_below_Lw hR hfL_lt h1L
      ⟨f Mw, f (Mw + 1), hfL_lt_M, hfM_lt_S, h2LM, h1MS, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- **Global `ShiftWall` at `Tω 0 = Mw + 1 = coreBound * (ω^ω + ω) + 1`.** -/
theorem Tω_shiftWall_zero (hR : presents (· ≤ 2) false rows) : ShiftWall rows (Tω 0) := by
  rw [Tω_zero]
  intro u hu
  rcases lt_trichotomy u Lw with huL | rfl | hLu
  · refine ⟨fun p q hp hq => Lw_const_lt hR huL ((Lw_lt_Mw.trans (lt_add_one _)).le.trans hp.le)
        ((Lw_lt_Mw.trans (lt_add_one _)).le.trans hq.le),
      fun z hz => Lw_no_rowTwo_crossing hR huL ((Lw_lt_Mw.trans (lt_add_one _)).le.trans hz.le)⟩
  · refine ⟨fun p q hp hq => iff_of_true
        (Lw_rowOne_all hR ((Lw_lt_Mw.trans (lt_add_one _)).le.trans hp.le))
        (Lw_rowOne_all hR ((Lw_lt_Mw.trans (lt_add_one _)).le.trans hq.le)),
      fun z hz => Lw_not_rowTwo_above_Mw hR ((lt_add_one Mw).trans hz)⟩
  · have hno : ∀ z > Mw + 1, ¬ rows 1 u z := fun z hz => by
      rcases lt_trichotomy u Mw with huM | rfl | hMu
      · exact not_rowOne_of_lt_Mw hR hLu huM ((lt_add_one Mw).trans hz).le
      · exact Mw_not_rowOne_above_succ hR hz
      · have heq : u = Mw + 1 := le_antisymm hu (Order.add_one_le_iff.2 hMu)
        rw [heq]; exact not_rows1_succ hR hz
    exact ⟨fun p q hp hq => iff_of_false (hno p hp) (hno q hq),
      fun z hz h2 => hno z hz (rows2_rows1 hR h2)⟩

/-! ### 2. Inductive Stage `Stage rows n` for all `n : ℕ` -/

private structure Stage (rows : Rows) (n : ℕ) : Prop where
  wall : ShiftWall rows (Tω n)
  L_rowOne : ∀ {y : Ord}, Lω n ≤ y → rows 1 (Lω n) y
  L_const_lt : ∀ {u p q : Ord}, u < Lω n → Lω n ≤ p → Lω n ≤ q → (rows 1 u p ↔ rows 1 u q)
  L_no_rowTwo_crossing : ∀ {u z : Ord}, u < Lω n → Lω n ≤ z → ¬ rows 2 u z
  B_rowTwo : ∀ k : ℕ, rows 2 (Lω n) (Bω n (k + 1))
  B_unique : ∀ k : ℕ, ∀ {u : Ord}, u < Bω n (k + 1) → (rows 2 u (Bω n (k + 1)) ↔ u = Lω n)
  B_no_rowOne : ∀ k : ℕ, ∀ {z : Ord}, Bω n (k + 1) < z → ¬ rows 1 (Bω n (k + 1)) z
  B_shift : ∀ k : ℕ, ∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
    (rows 1 (Bω n k + a) (Bω n k + b) ↔ rows 1 a b) ∧ (rows 2 (Bω n k + a) (Bω n k + b) ↔ rows 2 a b)
  not_rowOne_lt_M : ∀ {u z : Ord}, Lω n < u → u < Mω n → Mω n ≤ z → ¬ rows 1 u z
  M_rowTwo : rows 2 (Lω n) (Mω n)
  M_unique : ∀ {u : Ord}, u < Mω n → (rows 2 u (Mω n) ↔ u = Lω n)
  M_rowOne_succ : rows 1 (Mω n) (Mω n + 1)
  M_no_rowOne_above : ∀ {z : Ord}, Mω n + 1 < z → ¬ rows 1 (Mω n) z
  P_rowTwo : ∀ j : Fin n, rows 2 (Lω n) (Pω n (j.1 + 1))
  P_unique : ∀ j : Fin n, ∀ {u : Ord}, u < Pω n (j.1 + 1) → (rows 2 u (Pω n (j.1 + 1)) ↔ u = Lω n)
  P_no_rowOne : ∀ j : Fin n, ∀ {z : Ord}, Pω n (j.1 + 1) < z → ¬ rows 1 (Pω n (j.1 + 1)) z
  P_shift : ∀ j : Fin n, ∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
    (rows 1 (Pbase n j.1 + a) (Pbase n j.1 + b) ↔ rows 1 a b) ∧
    (rows 2 (Pbase n j.1 + a) (Pbase n j.1 + b) ↔ rows 2 a b)
  L_targets_iff : ∀ {y : Ord}, Lω n < y →
    (rows 2 (Lω n) y ↔ (∃ k : ℕ, y = Bω n (k + 1)) ∨ y = Mω n ∨ (∃ j : Fin n, y = Pω n (j.1 + 1)))
  no_rowOne_above_T : ∀ {u z : Ord}, Lω n < u → u ≤ Tω n → Tω n < z → ¬ rows 1 u z
  no_postP3 : ∀ {u : Ord}, u ≤ Tω n → rows 1 u (Tω n + 1) → ¬ PostP3Fork rows (n + 1) u
  no_p3_reach_T : ∀ {u x : Ord}, u < x → x ≤ Tω n → rows 2 u x → ¬ rows 1 x (Tω n + 1)
  no_cofinal_rowTwo : ∀ {y : Ord}, 0 < y → y ≤ Tω n → ¬ (∀ a < y, ∃ x, a < x ∧ x < y ∧ rows 2 x y)

private theorem PostP3Fork.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {u : Ord}
    (h : PostP3Fork rows k₂ u) : PostP3Fork rows k₁ u := by
  rcases h with ⟨m, s, hum, hms, h2m, h1s, g, hg_mono, hg⟩
  refine ⟨m, s, hum, hms, h2m, h1s, fun i => g ⟨i.1, i.2.trans_le hk⟩,
    fun i j hij => hg_mono hij, fun i => hg ⟨i.1, i.2.trans_le hk⟩⟩

private theorem stage_zero (hR : presents (· ≤ 2) false rows) : Stage rows 0 := by
  have hwall := Tω_shiftWall_zero hR
  refine
    { wall := hwall
      L_rowOne := fun {y} hy => by rw [Lω_zero] at hy ⊢; exact Lw_rowOne_all hR hy
      L_const_lt := fun {u p q} hu hp hq => by rw [Lω_zero] at hu hp hq; exact Lw_const_lt hR hu hp hq
      L_no_rowTwo_crossing := fun {u z} hu hz => by rw [Lω_zero] at hu hz; exact Lw_no_rowTwo_crossing hR hu hz
      B_rowTwo := fun k => by rw [Lω_zero, Bω_zero_n]; exact Lw_rowTwo_B hR k
      B_unique := fun k {u} hu => by rw [Bω_zero_n] at hu ⊢; rw [Lω_zero]; exact B_succ_unique_pred hR k hu
      B_no_rowOne := fun k {z} hz => by rw [Bω_zero_n] at hz ⊢; exact B_succ_not_rowOne hR k hz
      B_shift := fun k {a b} ha hab hb => by rw [Bω_zero_n]; exact B_block_shift hR k ha hab hb
      not_rowOne_lt_M := fun {u z} h1 h2 h3 => by
        rw [Lω_zero] at h1; rw [Mω_zero] at h2 h3; exact not_rowOne_of_lt_Mw hR h1 h2 h3
      M_rowTwo := by rw [Lω_zero, Mω_zero]; exact Lw_rowTwo_Mw hR
      M_unique := fun {u} hu => by rw [Mω_zero] at hu ⊢; rw [Lω_zero]; exact Mw_unique_pred hR hu
      M_rowOne_succ := by rw [Mω_zero]; exact Mw_rowOne_succ hR
      M_no_rowOne_above := fun {z} hz => by rw [Mω_zero] at hz ⊢; exact Mw_not_rowOne_above_succ hR hz
      P_rowTwo := fun j => j.elim0
      P_unique := fun j => j.elim0
      P_no_rowOne := fun j => j.elim0
      P_shift := fun j => j.elim0
      L_targets_iff := fun {y} hy => by
        rw [Lω_zero] at hy ⊢
        simp only [Bω_zero_n, Mω_zero, IsEmpty.exists_iff, or_false]
        rcases le_or_gt y Mw with hle | hgt
        · exact Lw_targets_le_Mw hR hy hle
        · refine iff_of_false (Lw_not_rowTwo_above_Mw hR hgt) ?_
          rintro (⟨k, rfl⟩ | rfl)
          · exact (B_lt_Mw (k + 1)).not_ge hgt.le
          · exact lt_irrefl _ hgt
      no_rowOne_above_T := fun {u z} h1 h2 h3 => by
        rw [Lω_zero] at h1
        rw [Tω_zero] at h2 h3
        rcases lt_trichotomy u Mw with hlt | rfl | hgt
        · exact not_rowOne_of_lt_Mw hR h1 hlt ((lt_add_one Mw).trans h3).le
        · exact Mw_not_rowOne_above_succ hR h3
        · have heq : u = Mw + 1 := le_antisymm h2 (Order.add_one_le_iff.2 hgt)
          rw [heq]; exact not_rows1_succ hR h3
      no_postP3 := fun {u} hu h1 hp3 => by
        rw [Tω_zero] at hu h1
        rcases lt_trichotomy u Lw with huL | rfl | hLu
        · exact no_p3_below_Lw hR huL
            (rows1_between hR huL.le ((Lw_lt_Mw.trans (lt_add_one _)).trans (lt_add_one _)).le h1)
            (hp3.mono (Nat.zero_le 1))
        · rcases hp3 with ⟨m, s, hLm, hms, h2m, h1s, g, _, hg⟩
          have hm_le : m ≤ Mw := le_of_not_gt fun hgt => Lw_not_rowTwo_above_Mw hR hgt h2m
          rcases (Lw_targets_le_Mw hR hLm hm_le).1 h2m with ⟨k, rfl⟩ | rfl
          · exact B_succ_not_rowOne hR k hms h1s
          · have hs_le : s ≤ Mw + 1 := le_of_not_gt fun hgt => Mw_not_rowOne_above_succ hR hgt h1s
            have hs_eq : s = Mw + 1 := le_antisymm hs_le (Order.add_one_le_iff.2 hms)
            have hg0 := hg ⟨0, Nat.zero_lt_one⟩
            rw [hs_eq] at hg0
            exact Lw_not_rowTwo_above_Mw hR ((lt_add_one Mw).trans hg0.1) hg0.2
        · rcases lt_trichotomy u Mw with hlt | rfl | hgt
          · exact not_rowOne_of_lt_Mw hR hLu hlt ((lt_add_one Mw).trans (lt_add_one _)).le h1
          · exact Mw_not_rowOne_above_succ hR (lt_add_one _) h1
          · have heq : u = Mw + 1 := le_antisymm hu (Order.add_one_le_iff.2 hgt)
            rw [heq] at h1; exact not_rows1_succ hR (lt_add_one _) h1
      no_p3_reach_T := fun {u x} hux hxT h2ux h1x => by
        rw [Tω_zero] at hxT h1x
        rcases lt_trichotomy x Lw with hxL | rfl | hLx
        · have huL : u < Lw := hux.trans hxL
          have h1u : rows 1 u Lw := rows1_between hR huL.le
            ((Lw_lt_Mw.trans (lt_add_one _)).trans (lt_add_one _)).le
            (by rw [(RnWilken313.agree hR).1]
                exact Alexander313.Wilken.PureRelations.R1_trans
                  ((RnWilken313.agree hR).1 ▸ rows2_rows1 hR h2ux)
                  ((RnWilken313.agree hR).1 ▸ h1x))
          have h1xL : rows 1 x Lw := rows1_between hR hxL.le
            ((Lw_lt_Mw.trans (lt_add_one _)).trans (lt_add_one _)).le h1x
          exact no_p3_below_Lw hR huL h1u ⟨x, Lw, hux, hxL, h2ux, h1xL, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
        · exact Lw_no_rowTwo_crossing hR hux le_rfl h2ux
        · rcases lt_trichotomy x Mw with hlt | rfl | hgt
          · exact not_rowOne_of_lt_Mw hR hLx hlt ((lt_add_one Mw).trans (lt_add_one _)).le h1x
          · exact Mw_not_rowOne_above_succ hR (lt_add_one _) h1x
          · have heq : x = Mw + 1 := le_antisymm hxT (Order.add_one_le_iff.2 hgt)
            rw [heq] at h1x; exact not_rows1_succ hR (lt_add_one _) h1x
      no_cofinal_rowTwo := fun {y} hy0 hyT hcof => by
        rw [Tω_zero] at hyT
        have hcongr : ∀ a < y, ∃ x, a < x ∧ x < y ∧ S2 2 x y := fun a ha => by
          obtain ⟨x, hax, hxy, h2⟩ := hcof a ha
          exact ⟨x, hax, hxy, by rwa [RnBeyondCore.rows2_congr S2_presents hR]⟩
        exact (Mw_add_one_lt_of_cofinal_rowTwo hy0 hcongr).not_ge hyT }

/-! ### 2a. Inductive step: pre-limit `ω`-fork `Bω (n + 1)` and limit `Mω (n + 1)` -/

private theorem finset_lt_mul_nat {X : Ord} (F : Finset Ord) (hF : ∀ x ∈ F, x < X * ω) :
    ∃ m : ℕ, ∀ x ∈ F, x < X * (m : Ord) := by
  induction F using Finset.induction with
  | empty => exact ⟨0, fun _ h => absurd h (by simp)⟩
  | @insert a s _ ih =>
    obtain ⟨m1, hm1⟩ := exists_mul_nat_lt_of_lt_mul_omega (hF a (Finset.mem_insert_self a s))
    obtain ⟨m2, hm2⟩ := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
    refine ⟨max m1 m2, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hm1.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_max_left m1 m2)) zero_le)
    · exact (hm2 x hx).trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_max_right m1 m2)) zero_le)

private theorem finset_lt_Bω (n : ℕ) (F : Finset Ord) (hF : ∀ x ∈ F, x < Mω n) :
    ∃ k : ℕ, ∀ x ∈ F, x < Bω n k := by
  induction F using Finset.induction with
  | empty => exact ⟨0, fun _ h => absurd h (by simp)⟩
  | @insert a s _ ih =>
    obtain ⟨k1, hk1⟩ := exists_Bω_gt_of_lt_Mω n (hF a (Finset.mem_insert_self a s))
    obtain ⟨k2, hk2⟩ := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
    refine ⟨max k1 k2, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hk1.trans_le ((Bω_strictMono n).monotone (le_max_left k1 k2))
    · exact (hk2 x hx).trans_le ((Bω_strictMono n).monotone (le_max_right k1 k2))

/-- Reusable finite-extension reflection lemma: if `Wstep` is a `ShiftWall` (`coreBound ≤ Wstep`),
`L' ≤ T' ≤ Wstep` with `ShiftWall rows T'`, `[Wstep * ω, Wstep * ω + (T' - L') + coreBound)` is
isomorphic to `[L', T' + coreBound)`, and the last open block `(base, base + coreBound)` is a
clean `(0, coreBound)`-shift with no `<₂`-target of `Wstep * ω`, then `Wstep * ω <₂ base + coreBound`. -/
private theorem rowTwo_of_shiftWall_prefix (hR : presents (· ≤ 2) false rows)
    {Wstep L' T' : Ord}
    (hWstep : ShiftWall rows Wstep) (hWstep_c : coreBound ≤ Wstep)
    (hL'_pos : 0 < L') (hL'_le_T' : L' ≤ T') (hT'_le : T' ≤ Wstep)
    (hT'_wall : ShiftWall rows T')
    (hL'_rowOne : ∀ {y}, L' ≤ y → rows 1 L' y)
    (hL'_const : ∀ {u p q}, u < L' → L' ≤ p → L' ≤ q → (rows 1 u p ↔ rows 1 u q))
    (hL'_noCross : ∀ {u z}, u < L' → L' ≤ z → ¬ rows 2 u z)
    (hL'_no_above : ∀ {u z}, L' < u → u ≤ T' → T' < z → ¬ rows 1 u z)
    (hL_no_above : ∀ {u z}, Wstep * ω < u → u ≤ Wstep * ω + (T' - L') →
      Wstep * ω + (T' - L') < z → ¬ rows 1 u z)
    (hno_inner2 : ∀ {d}, 0 < d → d < coreBound →
      ¬ rows 2 (Wstep * ω) (Wstep * ω + (T' - L') + d))
    (hblk : ∀ {a b}, 0 < a → a ≤ b → b < coreBound →
      (rows 1 (Wstep * ω + (T' - L') + a) (Wstep * ω + (T' - L') + b) ↔ rows 1 a b) ∧
      (rows 2 (Wstep * ω + (T' - L') + a) (Wstep * ω + (T' - L') + b) ↔ rows 2 a b))
    (hiso : ∀ {α β}, α < β → β < (T' - L') + coreBound →
      (rows 1 (Wstep * ω + α) (Wstep * ω + β) ↔ rows 1 (L' + α) (L' + β)) ∧
      (rows 2 (Wstep * ω + α) (Wstep * ω + β) ↔ rows 2 (L' + α) (L' + β))) :
    rows 2 (Wstep * ω) (Wstep * ω + (T' - L') + coreBound) := by
  have hWstep_pos : 0 < Wstep := coreBound_pos.trans_le hWstep_c
  let L := Wstep * ω
  let Δ := T' - L'
  let base := L + Δ
  let top := base + coreBound
  have hΔ_eq : L' + Δ = T' := Ordinal.add_sub_cancel_of_le hL'_le_T'
  have hL_le_base : L ≤ base := le_self_add
  have hL_rowOne : ∀ {y}, L ≤ y → rows 1 L y := fun hy =>
    hWstep.mul_omega_rowOne_all hR hWstep_c hy
  rw [(RnWilken313.agree hR).2]
  refine R2_of_finiteExtensionReflection L top (hL_le_base.trans le_self_add) fun F hF => ?_
  obtain ⟨m, hm⟩ := finset_lt_mul_nat (F.filter (· < L)) (fun x hx => (Finset.mem_filter.1 hx).2)
  let W : Ord := Wstep * (m : Ord)
  have hW : ShiftWall rows W := hWstep.mul_nat hR m
  have hW_top_lt : W + (T' + coreBound) < L := by
    have hsum : W + (T' + coreBound) ≤ Wstep * ((m + 2 : ℕ) : Ord) := by
      rw [Nat.cast_add, Nat.cast_ofNat, mul_add, mul_two_ord]
      exact (add_le_add_iff_left W).2 (add_le_add hT'_le hWstep_c)
    exact hsum.trans_lt (mul_nat_lt_mul_omega hWstep_pos (m + 2))
  let fold : Ord → Ord := fun x => if x < L then x else W + (L' + (x - L))
  have hfold_lt : ∀ x ∈ F, fold x < L := fun x hx => by
    dsimp only [fold]
    split_ifs with hxL
    · exact hxL
    · have hLx : L ≤ x := not_lt.1 hxL
      have hsub : x - L < Δ + coreBound := by
        rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hLx, ← add_assoc]
        exact hF x hx
      have hL'_lt : L' + (x - L) < T' + coreBound := by
        rw [← hΔ_eq, add_assoc]
        exact (add_lt_add_iff_left L').2 hsub
      exact ((add_lt_add_iff_left W).2 hL'_lt).trans hW_top_lt
  have hfold_pres : PreservesPattern F fold := by
    refine preservesPattern_of_lt hR fun x hx y hy hxy => ?_
    rcases lt_or_ge x L with hxL | hLx
    · have hxW : x < W := hm x (Finset.mem_filter.2 ⟨hx, hxL⟩)
      rcases lt_or_ge y L with hyL | hLy
      · simp only [fold, if_pos hxL, if_pos hyL]
        exact ⟨hxy, trivial, trivial⟩
      · simp only [fold, if_pos hxL, if_neg (not_lt.2 hLy)]
        have hWlt : W < W + (L' + (y - L)) :=
          lt_add_of_pos_right W (hL'_pos.trans_le le_self_add)
        have hWlt_y : W < y := (mul_nat_lt_mul_omega hWstep_pos m).trans_le hLy
        exact ⟨hxW.trans hWlt, (hW x hxW.le).1 _ _ hWlt hWlt_y,
          iff_of_false ((hW x hxW.le).2 _ hWlt) ((hW x hxW.le).2 _ hWlt_y)⟩
    · have hLy : L ≤ y := hLx.trans hxy.le
      simp only [fold, if_neg (not_lt.2 hLx), if_neg (not_lt.2 hLy)]
      let α := x - L
      let β := y - L
      have hx_eq : L + α = x := Ordinal.add_sub_cancel_of_le hLx
      have hy_eq : L + β = y := Ordinal.add_sub_cancel_of_le hLy
      have hαβ : α < β := by rw [← add_lt_add_iff_left L, hx_eq, hy_eq]; exact hxy
      have hβtop : β < Δ + coreBound := by
        rw [← add_lt_add_iff_left L, ← add_assoc, hy_eq]; exact hF y hy
      have hL'α_pos : 0 < L' + α := hL'_pos.trans_le le_self_add
      have hL'_lt : L' + α < L' + β := (add_lt_add_iff_left L').2 hαβ
      have hsh := hW.shift hR hL'α_pos hL'_lt.le
      have hiso' := hiso hαβ hβtop
      rw [hx_eq, hy_eq] at hiso'
      exact ⟨(add_lt_add_iff_left W).2 hL'_lt,
        hsh.1.trans hiso'.1.symm, hsh.2.trans hiso'.2.symm⟩
  refine ⟨fold, hfold_lt, fun x _ h => if_pos h, hfold_pres, ?_⟩
  intro G hG hinc
  let WT : Ord := W + T'
  have hWT_wall : ShiftWall rows WT := hW.add hR hT'_wall
  let D : Finset Ord := insert 0 ((G.filter (WT ≤ ·)).image (fun x => x - WT))
  have hD0 : (0 : Ord) ∈ D := Finset.mem_insert_self _ _
  have hDm : ∀ x ∈ G, WT ≤ x → x - WT ∈ D := fun x hx hWTx =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, hWTx⟩))
  have hD_lt : ∀ d ∈ D, d < L := by
    intro d hd
    rcases Finset.mem_insert.1 hd with rfl | hd'
    · exact mul_pos hWstep_pos omega0_pos
    · rcases Finset.mem_image.1 hd' with ⟨x, hx, rfl⟩
      exact (Ordinal.sub_le.2 le_add_self).trans_lt (hG x (Finset.mem_filter.1 hx).1)
  have hcL : coreBound ≤ L := hWstep_c.trans (Ordinal.le_mul_left Wstep omega0_pos)
  have hr1 : rows 1 coreBound L := coreBound_rowOne_all hR hcL
  rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection] at hr1
  obtain ⟨p, hp_lt, hp_fix, hp_pres⟩ := hr1.2 D hD_lt
  have hp0 : p 0 = 0 := hp_fix 0 hD0 coreBound_pos
  let unf : Ord → Ord := fun x =>
    if x < W + L' then x
    else if x ≤ WT then L + (x - (W + L'))
    else base + p (x - WT)
  have hunf_lt : ∀ x ∈ G, unf x < top := fun x hx => by
    dsimp only [unf]
    split_ifs with h1 h2
    · exact (hG x hx).trans (hL_le_base.trans_lt (lt_add_of_pos_right base coreBound_pos))
    · have hsub : x - (W + L') ≤ Δ := by
        rw [← add_le_add_iff_left (W + L'), Ordinal.add_sub_cancel_of_le (not_lt.1 h1),
          add_assoc, hΔ_eq]
        exact h2
      exact ((add_le_add_iff_left L).2 hsub).trans_lt (lt_add_of_pos_right base coreBound_pos)
    · exact (add_lt_add_iff_left base).2 (hp_lt _ (hDm x hx (not_le.1 h2).le))
  have hunf_fix : ∀ x ∈ F, unf (fold x) = x := fun x hx => by
    by_cases hxL : x < L
    · have hxW : x < W := hm x (Finset.mem_filter.2 ⟨hx, hxL⟩)
      have hxWL : x < W + L' := hxW.trans (lt_add_of_pos_right W hL'_pos)
      simp only [fold, if_pos hxL, unf, if_pos hxWL]
    · have hxl : L ≤ x := not_lt.1 hxL
      have hfx : fold x = W + L' + (x - L) := by simp only [fold, if_neg hxL, add_assoc]
      have hfx_ge : W + L' ≤ fold x := by rw [hfx]; exact le_self_add
      dsimp only [unf]
      rw [if_neg (not_lt.2 hfx_ge)]
      by_cases hfx_le : fold x ≤ WT
      · rw [if_pos hfx_le, hfx, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel_of_le hxl]
      · rw [if_neg hfx_le]
        have hWT_lt : WT < fold x := not_le.1 hfx_le
        have hbase_lt : base < x := by
          have h1 : W + L' + Δ = WT := by simp only [WT, add_assoc, hΔ_eq]
          rw [← h1, hfx] at hWT_lt
          have h2 := (add_lt_add_iff_left (W + L')).1 hWT_lt
          have h3 := (add_lt_add_iff_left L).2 h2
          rwa [Ordinal.add_sub_cancel_of_le hxl] at h3
        have hsub_eq : fold x - WT = x - base := by
          have h1 : WT + (x - base) = fold x := by
            rw [hfx]
            calc WT + (x - base)
                = (W + L' + Δ) + (x - base) := by simp only [WT, add_assoc, hΔ_eq]
              _ = W + L' + (Δ + (x - base)) := by rw [add_assoc]
              _ = W + L' + (x - L) := by
                    congr 1
                    apply add_left_cancel (a := L)
                    rw [← add_assoc]
                    change base + (x - base) = L + (x - L)
                    rw [Ordinal.add_sub_cancel_of_le hbase_lt.le, Ordinal.add_sub_cancel_of_le hxl]
          rw [← h1, Ordinal.add_sub_cancel]
        have hsub_lt : fold x - WT < coreBound := by
          rw [hsub_eq, ← add_lt_add_iff_left base, Ordinal.add_sub_cancel_of_le hbase_lt.le]
          exact hF x hx
        rw [hp_fix _ (hDm _ (hinc x hx) hWT_lt.le) hsub_lt, hsub_eq,
          Ordinal.add_sub_cancel_of_le hbase_lt.le]
  have hcross_R1 : ∀ {x z w : Ord}, x < W + L' → W + L' ≤ z → L ≤ w →
      (rows 1 x w ↔ rows 1 x z) ∧ (rows 2 x w ↔ rows 2 x z) := by
    intro x z w hx hz hw
    have hWL_lt_w : W + L' < w :=
      ((add_lt_add_iff_left W).2
        (hL'_le_T'.trans_lt (lt_add_of_pos_right T' coreBound_pos))).trans
        (hW_top_lt.trans_le hw)
    rcases le_or_gt x W with hxW | hWx_lt
    · have hWz : W < z := (lt_add_of_pos_right W hL'_pos).trans_le hz
      have hWw : W < w := (lt_add_of_pos_right W hL'_pos).trans hWL_lt_w
      exact ⟨(hW x hxW).1 w z hWw hWz,
        iff_of_false ((hW x hxW).2 w hWw) ((hW x hxW).2 z hWz)⟩
    · let a := x - W
      have hWa : W + a = x := Ordinal.add_sub_cancel_of_le hWx_lt.le
      have ha0 : 0 < a := by rw [← add_lt_add_iff_left W, add_zero, hWa]; exact hWx_lt
      have haL : a < L' := by rw [← add_lt_add_iff_left W, hWa]; exact hx
      have hW_le_z : W ≤ z := le_self_add.trans hz
      have hW_le_w : W ≤ w := le_self_add.trans hWL_lt_w.le
      let z' := z - W
      let w' := w - W
      have hz' : W + z' = z := Ordinal.add_sub_cancel_of_le hW_le_z
      have hw' : W + w' = w := Ordinal.add_sub_cancel_of_le hW_le_w
      have hLz' : L' ≤ z' := by rw [← add_le_add_iff_left W, hz']; exact hz
      have hLw' : L' ≤ w' := by rw [← add_le_add_iff_left W, hw']; exact hWL_lt_w.le
      have shw := hW.shift hR ha0 (haL.le.trans hLw')
      have shz := hW.shift hR ha0 (haL.le.trans hLz')
      rw [hWa, hw'] at shw
      rw [hWa, hz'] at shz
      exact ⟨(shw.1.trans (hL'_const haL hLw' hLz')).trans shz.1.symm,
        iff_of_false (fun r => hL'_noCross haL hLw' (shw.2.1 r))
          (fun r => hL'_noCross haL hLz' (shz.2.1 r))⟩
  have hunf_ge_L : ∀ {y : Ord}, y ∈ G → W + L' ≤ y → L ≤ unf y := fun _ hyl => by
    dsimp only [unf]
    rw [if_neg (not_lt.2 hyl)]
    split_ifs
    · exact le_self_add
    · exact hL_le_base.trans le_self_add
  have hunf_pres : PreservesPattern G unf := by
    apply preservesPattern_of_lt hR
    intro x hx y hy hxy
    by_cases hx1 : x < W + L'
    · by_cases hy1 : y < W + L'
      · simp only [unf, if_pos hx1, if_pos hy1]
        exact ⟨hxy, trivial, trivial⟩
      · have hyl : W + L' ≤ y := not_lt.1 hy1
        have hge := hunf_ge_L hy hyl
        have hlt' : x < unf y := (hG x hx).trans_le hge
        have hcr := hcross_R1 hx1 hyl hge
        simp only [unf, if_pos hx1]
        exact ⟨hlt', hcr.1, hcr.2⟩
    · have hxl : W + L' ≤ x := not_lt.1 hx1
      have hyl : W + L' ≤ y := hxl.trans hxy.le
      have hy1 : ¬ y < W + L' := not_lt.2 hyl
      by_cases hx2 : x ≤ WT
      · by_cases hy2 : y ≤ WT
        · -- R2, R2
          simp only [unf, if_neg hx1, if_neg hy1, if_pos hx2, if_pos hy2]
          have hαβ : x - (W + L') < y - (W + L') := RnAnFamily.sub_lt_sub_of_le hxl hxy
          have hβΔ : y - (W + L') ≤ Δ := by
            rw [← add_le_add_iff_left (W + L'), Ordinal.add_sub_cancel_of_le hyl, add_assoc, hΔ_eq]
            exact hy2
          have hβtop : y - (W + L') < Δ + coreBound :=
            hβΔ.trans_lt (lt_add_of_pos_right Δ coreBound_pos)
          have hiso' := hiso hαβ hβtop
          have hsh := hW.shift hR (hL'_pos.trans_le le_self_add)
            ((add_le_add_iff_left L').2 hαβ.le)
          rw [← add_assoc, ← add_assoc, Ordinal.add_sub_cancel_of_le hxl,
            Ordinal.add_sub_cancel_of_le hyl] at hsh
          exact ⟨(add_lt_add_iff_left L).2 hαβ, hiso'.1.trans hsh.1.symm, hiso'.2.trans hsh.2.symm⟩
        · -- R2, R3
          have hWTy : WT < y := not_le.1 hy2
          have hdy_pos : 0 < y - WT := by
            rw [← add_lt_add_iff_left WT, add_zero, Ordinal.add_sub_cancel_of_le hWTy.le]; exact hWTy
          have hp_pos : 0 < p (y - WT) := by
            rw [← hp0]; exact (hp_pres.2.1 _ hD0 _ (hDm y hy hWTy.le)).2 hdy_pos
          have hp_lt' : p (y - WT) < coreBound := hp_lt _ (hDm y hy hWTy.le)
          have hux_le_base : L + (x - (W + L')) ≤ base := by
            have hsub : x - (W + L') ≤ Δ := by
              rw [← add_le_add_iff_left (W + L'), Ordinal.add_sub_cancel_of_le hxl, add_assoc, hΔ_eq]
              exact hx2
            exact (add_le_add_iff_left L).2 hsub
          simp only [unf, if_neg hx1, if_neg hy1, if_pos hx2, if_neg hy2]
          refine ⟨hux_le_base.trans_lt (lt_add_of_pos_right base hp_pos), ?_, ?_⟩
          · rcases hxl.eq_or_lt with rfl | hWLx
            · simp only [Ordinal.sub_self, add_zero]
              have hr_src : rows 1 (W + L') y := by
                have h1 : rows 1 L' (y - W) := hL'_rowOne (by
                  rw [← add_le_add_iff_left W, Ordinal.add_sub_cancel_of_le (le_self_add.trans hyl)]
                  exact hyl)
                have hsh := hW.shift hR hL'_pos (by
                  rw [← add_le_add_iff_left W, Ordinal.add_sub_cancel_of_le (le_self_add.trans hyl)]
                  exact hyl)
                rw [Ordinal.add_sub_cancel_of_le (le_self_add.trans hyl)] at hsh
                exact hsh.1.2 h1
              exact iff_of_true (hL_rowOne (hL_le_base.trans le_self_add)) hr_src
            · have hL_ux : L < L + (x - (W + L')) :=
                lt_add_of_pos_right L (by
                  rw [← add_lt_add_iff_left (W + L'), add_zero, Ordinal.add_sub_cancel_of_le hWLx.le]
                  exact hWLx)
              have n1 : ¬ rows 1 (L + (x - (W + L'))) (base + p (y - WT)) :=
                hL_no_above hL_ux hux_le_base (lt_add_of_pos_right base hp_pos)
              have n2 : ¬ rows 1 x y := by
                have hWx : W < x := (lt_add_of_pos_right W hL'_pos).trans hWLx
                have hLx' : L' < x - W := by
                  rw [← add_lt_add_iff_left W, Ordinal.add_sub_cancel_of_le hWx.le]; exact hWLx
                have hx'T : x - W ≤ T' := by
                  rw [← add_le_add_iff_left W, Ordinal.add_sub_cancel_of_le hWx.le]; exact hx2
                have hTy' : T' < y - W := by
                  rw [← add_lt_add_iff_left W, Ordinal.add_sub_cancel_of_le (hWx.le.trans hxy.le)]
                  exact hWTy
                have hsh := hW.shift hR (hL'_pos.trans hLx') (hx'T.trans hTy'.le)
                rw [Ordinal.add_sub_cancel_of_le hWx.le,
                  Ordinal.add_sub_cancel_of_le (hWx.le.trans hxy.le)] at hsh
                exact fun r => hL'_no_above hLx' hx'T hTy' (hsh.1.1 r)
              exact iff_of_false n1 n2
          · have n2 : ¬ rows 2 x y := (hWT_wall x hx2).2 y hWTy
            rcases hxl.eq_or_lt with rfl | hWLx
            · simp only [Ordinal.sub_self, add_zero]
              exact iff_of_false (hno_inner2 hp_pos hp_lt') n2
            · have hL_ux : L < L + (x - (W + L')) :=
                lt_add_of_pos_right L (by
                  rw [← add_lt_add_iff_left (W + L'), add_zero, Ordinal.add_sub_cancel_of_le hWLx.le]
                  exact hWLx)
              exact iff_of_false
                (fun r => hL_no_above hL_ux hux_le_base (lt_add_of_pos_right base hp_pos) (rows2_rows1 hR r))
                n2
      · -- R3, R3
        have hWTx : WT < x := not_le.1 hx2
        have hWTy : WT < y := hWTx.trans hxy
        have hy2 : ¬ y ≤ WT := not_le.2 hWTy
        simp only [unf, if_neg hx1, if_neg hy1, if_neg hx2, if_neg hy2]
        have hdx_pos : 0 < x - WT := by
          rw [← add_lt_add_iff_left WT, add_zero, Ordinal.add_sub_cancel_of_le hWTx.le]; exact hWTx
        have hdx_dy : x - WT < y - WT := RnAnFamily.sub_lt_sub_of_le hWTx.le hxy
        have hpx_pos : 0 < p (x - WT) := by
          rw [← hp0]; exact (hp_pres.2.1 _ hD0 _ (hDm x hx hWTx.le)).2 hdx_pos
        have hpx_py : p (x - WT) < p (y - WT) :=
          (hp_pres.2.1 _ (hDm x hx hWTx.le) _ (hDm y hy hWTy.le)).2 hdx_dy
        have hpy_lt : p (y - WT) < coreBound := hp_lt _ (hDm y hy hWTy.le)
        have hsh_base := hblk hpx_pos hpx_py.le hpy_lt
        have hsh_WT := hWT_wall.shift hR hdx_pos hdx_dy.le
        rw [Ordinal.add_sub_cancel_of_le hWTx.le, Ordinal.add_sub_cancel_of_le hWTy.le] at hsh_WT
        have hp1 : rows 1 (p (x - WT)) (p (y - WT)) ↔ rows 1 (x - WT) (y - WT) := by
          rw [(RnWilken313.agree hR).1]
          exact hp_pres.2.2.1 _ (hDm x hx hWTx.le) _ (hDm y hy hWTy.le)
        have hp2 : rows 2 (p (x - WT)) (p (y - WT)) ↔ rows 2 (x - WT) (y - WT) := by
          rw [(RnWilken313.agree hR).2]
          exact hp_pres.2.2.2 _ (hDm x hx hWTx.le) _ (hDm y hy hWTy.le)
        exact ⟨(add_lt_add_iff_left base).2 hpx_py,
          (hsh_base.1.trans hp1).trans hsh_WT.1.symm,
          (hsh_base.2.trans hp2).trans hsh_WT.2.symm⟩
  exact ⟨unf, hunf_lt, hunf_fix, hunf_pres⟩
private theorem L_const_and_noCross_aux (hR : presents (· ≤ 2) false rows) (k : ℕ) {a : Ord}
    (ha : a < L k) :
    (∀ p q, L k ≤ p → L k ≤ q → (rows 1 a p ↔ rows 1 a q)) ∧
    (∀ z, L k ≤ z → ¬ rows 2 a z) := by
  cases k with
  | zero =>
    rw [L_zero] at ha ⊢
    have hno1 : ∀ z, coreBound ≤ z → ¬ rows 1 a z := fun z hz hr =>
      coreBound_min1_of hR a ha (rows1_between hR ha.le hz hr)
    exact ⟨fun p q hp hq => iff_of_false (hno1 p hp) (hno1 q hq),
      fun z hz hr => hno1 z hz (rows2_rows1 hR hr)⟩
  | succ m =>
    rw [← T_mul_omega_eq_L_succ m] at ha ⊢
    exact ⟨fun p q hp hq => (T_shiftWall hR m).mul_omega_const_lt hR (T_pos m) ha hp hq,
      fun z hz => (T_shiftWall hR m).mul_omega_no_rowTwo_crossing hR (T_pos m) ha hz⟩

private theorem L_no_rowOne_above_T_aux (hR : presents (· ≤ 2) false rows) (k : ℕ)
    {u z : Ord} (hLu : L k < u) (huT : u ≤ T k) (hTz : T k < z) :
    ¬ rows 1 u z := by
  rw [T_eq_L_add k] at huT hTz
  have h_ex : ∃ j : ℕ, u - L k < coreBound * (j : Ord) := by
    refine ⟨k + 1, ?_⟩
    rw [← add_lt_add_iff_left (L k), Ordinal.add_sub_cancel_of_le hLu.le]
    exact huT.trans_lt ((add_lt_add_iff_left _).2
      (mul_lt_mul_of_pos_left (Nat.cast_lt.2 (Nat.lt_succ_self k)) coreBound_pos))
  let j := Nat.find h_ex
  have hj_lt : u - L k < coreBound * (j : Ord) := Nat.find_spec h_ex
  have hj_pos : 0 < j := by
    by_contra hj0
    have hj' : j = 0 := Nat.eq_zero_of_not_pos hj0
    rw [hj', Nat.cast_zero, mul_zero] at hj_lt
    have hpos : 0 < u - L k := by
      rw [← add_lt_add_iff_left (L k), add_zero, Ordinal.add_sub_cancel_of_le hLu.le]; exact hLu
    exact hpos.not_ge hj_lt.le
  obtain ⟨i, hi_eq⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
  have hi_le : coreBound * (i : Ord) ≤ u - L k :=
    le_of_not_gt (Nat.find_min h_ex (by change i < j; rw [hi_eq]; exact Nat.lt_succ_self i))
  have hi_lt' : u - L k < coreBound * ((i + 1 : ℕ) : Ord) := by
    rw [show i + 1 = j from hi_eq.symm]; exact hj_lt
  have hi_le_k : i ≤ k := by
    have h1 : coreBound * (i : Ord) ≤ coreBound * (k : Ord) :=
      hi_le.trans ((add_le_add_iff_left (L k)).1 (by rwa [Ordinal.add_sub_cancel_of_le hLu.le]))
    exact Nat.cast_le.1 ((mul_le_mul_iff_right₀ coreBound_pos).1 h1)
  rcases hi_le.eq_or_lt with hEq | hGt
  · have hi_pos : 0 < i := by
      by_contra hi0
      have hi' : i = 0 := Nat.eq_zero_of_not_pos hi0
      rw [hi', Nat.cast_zero, mul_zero] at hEq
      have hpos : 0 < u - L k := by
        rw [← add_lt_add_iff_left (L k), add_zero, Ordinal.add_sub_cancel_of_le hLu.le]; exact hLu
      exact hpos.ne hEq
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
    have hu_eq : u = coreBound * (ω ^ (k : Ord) + ((i' + 1 : ℕ) : Ord)) := by
      rw [← Ordinal.add_sub_cancel_of_le hLu.le, ← hEq, L, mul_add]
    have hle_T : coreBound * (ω ^ (k : Ord) + ((i' + 1 : ℕ) : Ord)) ≤ L k + coreBound * (k : Ord) := by
      rw [← hu_eq]; exact huT
    rw [hu_eq]
    exact L_target_not_rowOne hR k ⟨i', hi_le_k⟩ (hle_T.trans_lt hTz)
  · have hi_lt_k : i < k := by
      rcases hi_le_k.lt_or_eq with hlt | hEqk
      · exact hlt
      · exfalso
        have hle' : u - L k ≤ coreBound * (k : Ord) :=
          (add_le_add_iff_left (L k)).1 (by rwa [Ordinal.add_sub_cancel_of_le hLu.le])
        rw [hEqk] at hGt
        exact hGt.not_ge hle'
    have htop_le : L k + coreBound * (i : Ord) + coreBound ≤ L k + coreBound * (k : Ord) := by
      rw [add_assoc, ← mul_add_one, ← Nat.cast_succ]
      exact (add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hi_lt_k) coreBound_pos.le)
    exact no_rowOne_from_interior_core hR
      (by rw [← Ordinal.add_sub_cancel_of_le hLu.le]; exact (add_lt_add_iff_left _).2 hGt)
      (by rw [← Ordinal.add_sub_cancel_of_le hLu.le, add_assoc, ← mul_add_one, ← Nat.cast_succ]
          exact (add_lt_add_iff_left _).2 hi_lt')
      (htop_le.trans hTz.le)
      (fun ha hab hb => L_block_shift hR k ⟨i, hi_lt_k⟩ ha hab hb)

private structure BInner (rows : Rows) (n k : ℕ) : Prop where
  rowTwo : ∀ i < k, rows 2 (Lω (n + 1)) (Bω (n + 1) (i + 1))
  unique : ∀ i < k, ∀ {u : Ord}, u < Bω (n + 1) (i + 1) →
    (rows 2 u (Bω (n + 1) (i + 1)) ↔ u = Lω (n + 1))
  no_rowOne_target : ∀ i < k, ∀ {z : Ord}, Bω (n + 1) (i + 1) < z →
    ¬ rows 1 (Bω (n + 1) (i + 1)) z
  block_shift : ∀ i < k, ∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
    (rows 1 (Bω (n + 1) i + a) (Bω (n + 1) i + b) ↔ rows 1 a b) ∧
    (rows 2 (Bω (n + 1) i + a) (Bω (n + 1) i + b) ↔ rows 2 a b)
  no_rowOne_above : ∀ {u z : Ord}, Lω (n + 1) < u → u ≤ Bω (n + 1) k → Bω (n + 1) k < z →
    ¬ rows 1 u z
  targets_le : ∀ {y : Ord}, Lω (n + 1) < y → y ≤ Bω (n + 1) k →
    (rows 2 (Lω (n + 1)) y ↔ ∃ i < k, y = Bω (n + 1) (i + 1))

private theorem bInner_all (hR : presents (· ≤ 2) false rows) (n : ℕ) (ih : Stage rows n) :
    ∀ k : ℕ, BInner rows n k := by
  have hL_eq : Lω (n + 1) = Tω n * ω := (Tω_mul_omega_eq_Lω_succ n).symm
  have hL_rowOne : ∀ {y : Ord}, Lω (n + 1) ≤ y → rows 1 (Lω (n + 1)) y := fun hy => by
    rw [hL_eq] at hy ⊢; exact ih.wall.mul_omega_rowOne_all hR (coreBound_le_Tω n) hy
  have hL_const : ∀ {u p q : Ord}, u < Lω (n + 1) → Lω (n + 1) ≤ p → Lω (n + 1) ≤ q →
      (rows 1 u p ↔ rows 1 u q) := fun hu hp hq => by
    rw [hL_eq] at hu hp hq; exact ih.wall.mul_omega_const_lt hR (Tω_pos n) hu hp hq
  have hL_noCross : ∀ {u z : Ord}, u < Lω (n + 1) → Lω (n + 1) ≤ z → ¬ rows 2 u z := fun hu hz => by
    rw [hL_eq] at hu hz; exact ih.wall.mul_omega_no_rowTwo_crossing hR (Tω_pos n) hu hz
  intro k
  induction k with
  | zero =>
    refine
      { rowTwo := fun _ h => absurd h (Nat.not_lt_zero _)
        unique := fun _ h => absurd h (Nat.not_lt_zero _)
        no_rowOne_target := fun _ h => absurd h (Nat.not_lt_zero _)
        block_shift := fun _ h => absurd h (Nat.not_lt_zero _)
        no_rowOne_above := fun h1 h2 => by rw [Bω_zero] at h2; exact absurd (h1.trans_le h2) (lt_irrefl _)
        targets_le := fun h1 h2 => by rw [Bω_zero] at h2; exact absurd (h1.trans_le h2) (lt_irrefl _) }
  | succ k ihk =>
    let base := Bω (n + 1) k
    let top := Bω (n + 1) (k + 1)
    have htop_eq : top = base + coreBound := Bω_succ (n + 1) k
    have hL_le_base : Lω (n + 1) ≤ base := Lω_le_Bω (n + 1) k
    -- (a) No `<₂`-target of `Lω (n + 1)` strictly inside `(base, top)`
    have hnoShort : ∀ y, base < y → y < top → ¬ rows 2 (Lω (n + 1)) y := by
      intro y hby hyt h2y
      let D : Set Ord := {d | base < d ∧ rows 2 (Lω (n + 1)) d}
      have hDne : D.Nonempty := ⟨y, hby, h2y⟩
      let d := sInf D
      have hd : base < d ∧ rows 2 (Lω (n + 1)) d := csInf_mem hDne
      have hdt : d < base + coreBound := by
        rw [← htop_eq]; exact (csInf_le' (s := D) ⟨hby, h2y⟩).trans_lt hyt
      have hC : ∀ u ≤ base, ∀ p q, base < p → p < d → base < q → q < d →
          (rows 1 u p ↔ rows 1 u q) ∧ (rows 2 u p ↔ rows 2 u q) := by
        intro u hu p q hbp hpd hbq hqd
        rcases lt_trichotomy u (Lω (n + 1)) with huL | rfl | hLu
        · exact ⟨hL_const huL (hL_le_base.trans hbp.le) (hL_le_base.trans hbq.le),
            iff_of_false (hL_noCross huL (hL_le_base.trans hbp.le))
              (hL_noCross huL (hL_le_base.trans hbq.le))⟩
        · exact ⟨iff_of_true (hL_rowOne (hL_le_base.trans hbp.le))
              (hL_rowOne (hL_le_base.trans hbq.le)),
            iff_of_false (fun r => hpd.not_ge (csInf_le' (s := D) ⟨hbp, r⟩))
              (fun r => hqd.not_ge (csInf_le' (s := D) ⟨hbq, r⟩))⟩
        · have np := ihk.no_rowOne_above hLu hu hbp
          have nq := ihk.no_rowOne_above hLu hu hbq
          exact ⟨iff_of_false np nq,
            iff_of_false (fun r => np (rows2_rows1 hR r)) (fun r => nq (rows2_rows1 hR r))⟩
      exact ih.wall.noShort_above hR (coreBound_le_Tω n) hd.1 hdt hC (hL_eq ▸ hd.2)
    have hno_inner2 : ∀ {d : Ord}, 0 < d → d < coreBound → ¬ rows 2 (Lω (n + 1)) (base + d) :=
      fun hd0 hdB => hnoShort _ (lt_add_of_pos_right base hd0)
        (by rw [htop_eq]; exact (add_lt_add_iff_left base).2 hdB)
    -- (b) Block shift on `(base, top)`
    have hshift_k : ∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
        (rows 1 (base + a) (base + b) ↔ rows 1 a b) ∧ (rows 2 (base + a) (base + b) ↔ rows 2 a b) := by
      intro a b ha hab hb
      refine shift_of_const_on hR ha hab fun u hu p q hp hp' hq hq' => ?_
      have hp_lt : p < top := hp'.trans_lt (by rw [htop_eq]; exact (add_lt_add_iff_left base).2 hb)
      have hq_lt : q < top := hq'.trans_lt (by rw [htop_eq]; exact (add_lt_add_iff_left base).2 hb)
      rcases lt_trichotomy u (Lω (n + 1)) with huL | rfl | hLu
      · exact ⟨hL_const huL (hL_le_base.trans hp.le) (hL_le_base.trans hq.le),
          iff_of_false (hL_noCross huL (hL_le_base.trans hp.le))
            (hL_noCross huL (hL_le_base.trans hq.le))⟩
      · exact ⟨iff_of_true (hL_rowOne (hL_le_base.trans hp.le)) (hL_rowOne (hL_le_base.trans hq.le)),
          iff_of_false (hnoShort p hp hp_lt) (hnoShort q hq hq_lt)⟩
      · exact ⟨iff_of_false (ihk.no_rowOne_above hLu hu hp) (ihk.no_rowOne_above hLu hu hq),
          iff_of_false (fun h2 => ihk.no_rowOne_above hLu hu hp (rows2_rows1 hR h2))
            (fun h2 => ihk.no_rowOne_above hLu hu hq (rows2_rows1 hR h2))⟩
    -- (c) No `<₁` from `(Lω (n + 1), top)` to `≥ top`
    have hno_rowOne_lt_top : ∀ {u z : Ord}, Lω (n + 1) < u → u < top → top ≤ z → ¬ rows 1 u z := by
      intro u z hLu hu hz
      rcases le_or_gt u base with hle | hgt
      · have hbt : base < top := by rw [htop_eq]; exact lt_add_of_pos_right base coreBound_pos
        exact ihk.no_rowOne_above hLu hle (hbt.trans_le hz)
      · exact no_rowOne_from_interior_core hR hgt (htop_eq ▸ hu) (htop_eq ▸ hz)
          (fun ha hab hb => hshift_k ha hab hb)
    -- (d) Prefix isomorphism `[Lω (n + 1), top) ≃ [L k, T k + coreBound)`
    have hiso : ∀ {α β : Ord}, α < β → β < coreBound * (k : Ord) + coreBound →
        (rows 1 (Lω (n + 1) + α) (Lω (n + 1) + β) ↔ rows 1 (L k + α) (L k + β)) ∧
        (rows 2 (Lω (n + 1) + α) (Lω (n + 1) + β) ↔ rows 2 (L k + α) (L k + β)) := by
      intro α β hαβ hβtop
      have hβtop' : β < coreBound * ((k + 1 : ℕ) : Ord) := by
        rwa [Nat.cast_succ, mul_add_one]
      rcases eq_zero_or_pos α with rfl | hα0
      · simp only [add_zero]
        refine ⟨iff_of_true (hL_rowOne le_self_add) (L_rowOne_all hR k le_self_add), ?_⟩
        rcases le_or_gt β (coreBound * (k : Ord)) with hβk | hkβ
        · rw [ihk.targets_le (lt_add_of_pos_right _ hαβ) ((add_le_add_iff_left _).2 hβk)]
          have hLk2 := L_rowTwo_targets_iff hR k (lt_add_of_pos_right (L k) hαβ)
          change rows 2 (L k) (L k + β) ↔ _ at hLk2
          rw [hLk2]
          constructor
          · rintro ⟨i, hi, heq⟩
            refine ⟨⟨i, hi⟩, ?_⟩
            have hβeq : β = coreBound * ((i + 1 : ℕ) : Ord) := add_left_cancel heq
            rw [L, hβeq, mul_add]
          · rintro ⟨i, heq⟩
            refine ⟨i.val, i.isLt, ?_⟩
            have hβeq : β = coreBound * ((i.val + 1 : ℕ) : Ord) := by
              rw [L, mul_add] at heq; exact add_left_cancel heq
            rw [Bω, hβeq]
        · have hno1 : ¬ rows 2 (Lω (n + 1)) (Lω (n + 1) + β) :=
            hnoShort _ ((add_lt_add_iff_left _).2 hkβ)
              (by rw [show top = Lω (n + 1) + coreBound * ((k + 1 : ℕ) : Ord) from rfl]
                  exact (add_lt_add_iff_left _).2 hβtop')
          have hno2 : ¬ rows 2 (L k) (L k + β) := by
            have hTlt : T k < L k + β := by rw [T_eq_L_add]; exact (add_lt_add_iff_left _).2 hkβ
            exact (T_shiftWall hR k (L k) (by rw [T_eq_L_add]; exact le_self_add)).2 _ hTlt
          exact iff_of_false hno1 hno2
      · -- `0 < α < β < coreBound * (k + 1)`
        have h_ex : ∃ j : ℕ, α < coreBound * (j : Ord) := ⟨k + 1, hαβ.trans hβtop'⟩
        let j := Nat.find h_ex
        have hj_lt : α < coreBound * (j : Ord) := Nat.find_spec h_ex
        have hj_pos : 0 < j := by
          by_contra hj0
          have hj' : j = 0 := Nat.eq_zero_of_not_pos hj0
          rw [hj', Nat.cast_zero, mul_zero] at hj_lt
          exact hα0.not_ge hj_lt.le
        obtain ⟨i, hi_eq⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
        have hi_le : coreBound * (i : Ord) ≤ α :=
          le_of_not_gt (Nat.find_min h_ex (by change i < j; rw [hi_eq]; exact Nat.lt_succ_self i))
        have hi_lt : α < coreBound * ((i + 1 : ℕ) : Ord) := by
          rw [show i + 1 = j from hi_eq.symm]; exact hj_lt
        have hi_le_k : i ≤ k := by
          have hlt : coreBound * (i : Ord) < coreBound * ((k + 1 : ℕ) : Ord) :=
            hi_le.trans_lt (hαβ.trans hβtop')
          exact Nat.lt_succ_iff.1 (Nat.cast_lt.1 ((mul_lt_mul_iff_right₀ coreBound_pos).1 hlt))
        rcases hi_le.eq_or_lt with hEq | hGt
        · have hi_pos : 0 < i := by
            by_contra hi0
            have hi' : i = 0 := Nat.eq_zero_of_not_pos hi0
            rw [hi', Nat.cast_zero, mul_zero] at hEq
            exact hα0.ne hEq
          obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
          have hi'_lt : i' < k := Nat.lt_of_succ_le hi_le_k
          have h1L : ¬ rows 1 (Lω (n + 1) + α) (Lω (n + 1) + β) := by
            rw [← hEq]; exact ihk.no_rowOne_target i' hi'_lt ((add_lt_add_iff_left _).2 (hEq ▸ hαβ))
          have h1R : ¬ rows 1 (L k + α) (L k + β) := by
            have heq : L k + α = coreBound * (ω ^ (k : Ord) + ((i' + 1 : ℕ) : Ord)) := by
              rw [← hEq, L, mul_add]
            rw [heq]
            exact L_target_not_rowOne hR k ⟨i', hi'_lt⟩ (by rw [← heq]; exact (add_lt_add_iff_left _).2 hαβ)
          exact ⟨iff_of_false h1L h1R,
            iff_of_false (fun h2 => h1L (rows2_rows1 hR h2)) (fun h2 => h1R (rows2_rows1 hR h2))⟩
        · rcases lt_or_ge β (coreBound * ((i + 1 : ℕ) : Ord)) with hβ_in | hβ_out
          · let a := α - coreBound * (i : Ord)
            let b := β - coreBound * (i : Ord)
            have ha_eq : coreBound * (i : Ord) + a = α := Ordinal.add_sub_cancel_of_le hGt.le
            have hb_eq : coreBound * (i : Ord) + b = β := Ordinal.add_sub_cancel_of_le (hGt.le.trans hαβ.le)
            have ha0 : 0 < a := by rw [← add_lt_add_iff_left (coreBound * (i : Ord)), add_zero, ha_eq]; exact hGt
            have hab : a ≤ b := by rw [← add_le_add_iff_left (coreBound * (i : Ord)), ha_eq, hb_eq]; exact hαβ.le
            have hbB : b < coreBound := by
              rw [← add_lt_add_iff_left (coreBound * (i : Ord)), hb_eq, ← mul_add_one, ← Nat.cast_succ]
              exact hβ_in
            rw [← ha_eq, ← hb_eq, ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc]
            have s1 : (rows 1 (Bω (n + 1) i + a) (Bω (n + 1) i + b) ↔ rows 1 a b) ∧
                (rows 2 (Bω (n + 1) i + a) (Bω (n + 1) i + b) ↔ rows 2 a b) := by
              rcases hi_le_k.lt_or_eq with hilt | rfl
              · exact ihk.block_shift i hilt ha0 hab hbB
              · exact hshift_k ha0 hab hbB
            have s2 : (rows 1 (L k + coreBound * (i : Ord) + a) (L k + coreBound * (i : Ord) + b) ↔ rows 1 a b) ∧
                (rows 2 (L k + coreBound * (i : Ord) + a) (L k + coreBound * (i : Ord) + b) ↔ rows 2 a b) := by
              rcases hi_le_k.lt_or_eq with hilt | hEqk
              · exact L_block_shift hR k ⟨i, hilt⟩ ha0 hab hbB
              · rw [hEqk]
                have sh := T_shift hR k ha0 hab
                rwa [T_eq_L_add k] at sh
            exact ⟨s1.1.trans s2.1.symm, s1.2.trans s2.2.symm⟩
          · have h1L : ¬ rows 1 (Lω (n + 1) + α) (Lω (n + 1) + β) :=
              no_rowOne_from_interior_core hR
                ((add_lt_add_iff_left _).2 hGt)
                (by rw [add_assoc, ← mul_add_one, ← Nat.cast_succ]; exact (add_lt_add_iff_left _).2 hi_lt)
                (by rw [add_assoc, ← mul_add_one, ← Nat.cast_succ]; exact (add_le_add_iff_left _).2 hβ_out)
                (fun ha hab hb => by
                  rcases hi_le_k.lt_or_eq with hilt | hEqk
                  · exact ihk.block_shift i hilt ha hab hb
                  · rw [hEqk]; exact hshift_k ha hab hb)
            have h1R : ¬ rows 1 (L k + α) (L k + β) :=
              no_rowOne_from_interior_core hR
                ((add_lt_add_iff_left _).2 hGt)
                (by rw [add_assoc, ← mul_add_one, ← Nat.cast_succ]; exact (add_lt_add_iff_left _).2 hi_lt)
                (by rw [add_assoc, ← mul_add_one, ← Nat.cast_succ]; exact (add_le_add_iff_left _).2 hβ_out)
                (fun ha hab hb => by
                  rcases hi_le_k.lt_or_eq with hilt | hEqk
                  · exact L_block_shift hR k ⟨i, hilt⟩ ha hab hb
                  · rw [hEqk]
                    have sh := T_shift hR k ha hab
                    rwa [T_eq_L_add k] at sh)
            exact ⟨iff_of_false h1L h1R,
              iff_of_false (fun h2 => h1L (rows2_rows1 hR h2)) (fun h2 => h1R (rows2_rows1 hR h2))⟩
    -- (e) Prove `rows 2 (Lω (n + 1)) top` via `rowTwo_of_shiftWall_prefix` with `L' = L k`, `T' = T k`
    have h2_top : rows 2 (Lω (n + 1)) top := by
      have hΔ : T k - L k = coreBound * (k : Ord) := by
        rw [T_eq_L_add k, Ordinal.add_sub_cancel]
      have hTk_le : T k ≤ Tω n :=
        (T_lt_mul_omega_pow_omega k).le.trans
          ((Lω_zero ▸ Lω_strictMono.monotone (Nat.zero_le n)).trans (Lω_lt_Tω n).le)
      have hres := rowTwo_of_shiftWall_prefix hR ih.wall (coreBound_le_Tω n)
        (L_pos k) (by rw [T_eq_L_add k]; exact le_self_add) hTk_le (T_shiftWall hR k)
        (fun hy => L_rowOne_all hR k hy)
        (fun hu hp hq => (L_const_and_noCross_aux hR k hu).1 _ _ hp hq)
        (fun hu hz => (L_const_and_noCross_aux hR k hu).2 _ hz)
        (fun h1 h2 h3 => L_no_rowOne_above_T_aux hR k h1 h2 h3)
        (fun h1 h2 h3 => by rw [← hL_eq] at h1; rw [hΔ, ← hL_eq] at h2 h3; exact ihk.no_rowOne_above h1 h2 h3)
        (fun hd0 hdB => by rw [hΔ, ← hL_eq]; exact hno_inner2 hd0 hdB)
        (fun ha hab hb => by rw [hΔ, ← hL_eq]; exact hshift_k ha hab hb)
        (fun h1 h2 => by rw [hΔ] at h2; rw [← hL_eq]; exact hiso h1 h2)
      rw [hΔ, ← hL_eq] at hres
      exact htop_eq.symm ▸ hres
    -- (f) `top` has unique `<₂`-predecessor `Lω (n + 1)` and no proper `<₁`-successor
    have huniq_top : ∀ {u : Ord}, u < top → (rows 2 u top ↔ u = Lω (n + 1)) := fun {u} hu => by
      constructor
      · intro h2u
        rcases lt_trichotomy u (Lω (n + 1)) with huL | rfl | hLu
        · exact absurd h2u (hL_noCross huL (Lω_le_Bω (n + 1) (k + 1)))
        · rfl
        · exact absurd (rows2_rows1 hR h2u) (hno_rowOne_lt_top hLu hu le_rfl)
      · rintro rfl; exact h2_top
    have hno_rowOne_top : ∀ {z : Ord}, top < z → ¬ rows 1 top z := fun {z} hz h1 => by
      rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection] at h1
      let F : Finset Ord := {Lω (n + 1), base, top}
      have hbase_top : base < top := by rw [htop_eq]; exact lt_add_of_pos_right base coreBound_pos
      have hL_top : Lω (n + 1) < top := hL_le_base.trans_lt hbase_top
      have hF : ∀ x ∈ F, x < z := by
        intro x hx
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hL_top.trans hz
        · exact hbase_top.trans hz
        · exact hz
      obtain ⟨f, hmaps, hfix, hpres⟩ := h1.2 F hF
      have hL_mem : Lω (n + 1) ∈ F := by simp [F]
      have hbase_mem : base ∈ F := by simp [F]
      have htop_mem : top ∈ F := by simp [F]
      have hz_top : f top < top := hmaps top htop_mem
      have hbase_lt_z : base < f top := by
        have hlt := (hpres.2.1 base hbase_mem top htop_mem).2 hbase_top
        rwa [hfix base hbase_mem hbase_top] at hlt
      have h2z : rows 2 (Lω (n + 1)) (f top) := by
        have hr := (hpres.2.2.2 _ hL_mem _ htop_mem).2 ((RnWilken313.agree hR).2 ▸ h2_top)
        rw [hfix _ hL_mem hL_top, ← (RnWilken313.agree hR).2] at hr
        exact hr
      exact hnoShort (f top) hbase_lt_z hz_top h2z
    -- Package `BInner rows n (k + 1)`
    refine
      { rowTwo := fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
          · exact ihk.rowTwo i hlt
          · exact h2_top
        unique := fun i hi {u} hu => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
          · exact ihk.unique i hlt hu
          · exact huniq_top hu
        no_rowOne_target := fun i hi {z} hz => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
          · exact ihk.no_rowOne_target i hlt hz
          · exact hno_rowOne_top hz
        block_shift := fun i hi {a b} ha hab hb => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
          · exact ihk.block_shift i hlt ha hab hb
          · exact hshift_k ha hab hb
        no_rowOne_above := fun {u z} hLu hu hz => by
          rcases hu.lt_or_eq with hlt | rfl
          · exact hno_rowOne_lt_top hLu hlt hz.le
          · exact hno_rowOne_top hz
        targets_le := fun {y} hLy hy => by
          rcases le_or_gt y base with hyb | hby
          · rw [ihk.targets_le hLy hyb]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi.trans (Nat.lt_succ_self k), rfl⟩
            · rintro ⟨i, hi, rfl⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
              · exact ⟨i, hlt, rfl⟩
              · rw [heq] at hyb; exact absurd hyb (Bω_strictMono (n + 1) (Nat.lt_succ_self k)).not_ge
          · rcases hy.lt_or_eq with hlt | rfl
            · refine iff_of_false (hnoShort y hby hlt) ?_
              rintro ⟨i, hi, rfl⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hilt | heq
              · exact hby.not_ge ((Bω_strictMono (n + 1)).monotone (Nat.succ_le_of_lt hilt))
              · exact lt_irrefl _ (heq ▸ hlt)
            · exact iff_of_true h2_top ⟨k, Nat.lt_succ_self k, rfl⟩ }

/-! ### 2b. Limit `<₂`-target `Mω (n + 1)` and sharp `P₃` reach `Mω (n + 1) + 1` -/

private theorem no_p3_reach_L_succ (hR : presents (· ≤ 2) false rows) (n : ℕ) (ih : Stage rows n)
    {u x : Ord} (hux : u < x) (hxL : x < Lω (n + 1)) (h2ux : rows 2 u x)
    (h1x : rows 1 x (Lω (n + 1))) : False := by
  have hL_eq : Lω (n + 1) = Tω n * ω := (Tω_mul_omega_eq_Lω_succ n).symm
  rw [hL_eq] at hxL h1x
  obtain ⟨r, hr_le, hr_lt⟩ := exists_block_of_lt_mul_omega hxL
  have h_block_lt : Tω n * ((r + 1 : ℕ) : Ord) + 1 ≤ Tω n * ω :=
    Order.add_one_le_iff.2 (mul_nat_lt_mul_omega (Tω_pos n) (r + 1))
  have h1x' : rows 1 x (Tω n * ((r + 1 : ℕ) : Ord) + 1) :=
    rows1_between hR (hr_lt.le.trans (lt_add_one _).le) h_block_lt h1x
  rcases hr_le.eq_or_lt with rfl | hr_gt
  · have hr_pos : 0 < r := by
      by_contra hr0
      have hr' : r = 0 := Nat.eq_zero_of_not_pos hr0
      rw [hr', Nat.cast_zero, mul_zero] at hux
      exact (zero_le.not_gt hux)
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
    have hsh := ih.wall.mul_nat_shift hR r' (Tω_pos n) (lt_add_one (Tω n)).le
    have h1_eq : Tω n * (r' : Ord) + Tω n = Tω n * ((r' + 1 : ℕ) : Ord) := by
      rw [Nat.cast_succ, mul_add_one]
    have h1_lt_eq : Tω n * (r' : Ord) + (Tω n + 1) ≤ Tω n * ((r' + 1 + 1 : ℕ) : Ord) + 1 := by
      rw [← add_assoc, h1_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.le_succ _)) zero_le) le_rfl
    have h1_small : rows 1 (Tω n * (r' : Ord) + Tω n) (Tω n * (r' : Ord) + (Tω n + 1)) :=
      rows1_between hR (by rw [← add_assoc]; exact (lt_add_one _).le) h1_lt_eq (by rwa [h1_eq])
    exact ih.no_rowOne_above_T (Lω_lt_Tω n) le_rfl (lt_add_one (Tω n)) (hsh.1.1 h1_small)
  · have hu_gt : Tω n * (r : Ord) < u := by
      by_contra hle
      exact (ih.wall.mul_nat hR r u (not_lt.1 hle)).2 x hr_gt h2ux
    let u' := u - Tω n * (r : Ord)
    let x' := x - Tω n * (r : Ord)
    have hu_eq : Tω n * (r : Ord) + u' = u := Ordinal.add_sub_cancel_of_le hu_gt.le
    have hx_eq : Tω n * (r : Ord) + x' = x := Ordinal.add_sub_cancel_of_le hr_gt.le
    have hu'_pos : 0 < u' := by rw [← add_lt_add_iff_left (Tω n * (r : Ord)), add_zero, hu_eq]; exact hu_gt
    have hu'_lt_x' : u' < x' := by rw [← add_lt_add_iff_left (Tω n * (r : Ord)), hu_eq, hx_eq]; exact hux
    have hx'_lt : x' < Tω n := by
      rw [← add_lt_add_iff_left (Tω n * (r : Ord)), hx_eq, ← mul_add_one, ← Nat.cast_succ]
      exact hr_lt
    have hsh2 := ih.wall.mul_nat_shift hR r hu'_pos hu'_lt_x'.le
    rw [hu_eq, hx_eq] at hsh2
    have h2' : rows 2 u' x' := hsh2.2.1 h2ux
    have hsh1 := ih.wall.mul_nat_shift hR r (hu'_pos.trans hu'_lt_x') (hx'_lt.le.trans (lt_add_one _).le)
    rw [hx_eq, ← add_assoc, ← mul_add_one, ← Nat.cast_succ] at hsh1
    exact ih.no_p3_reach_T hu'_lt_x' hx'_lt.le h2' (hsh1.1.1 h1x')

private structure MStage (rows : Rows) (n : ℕ) : Prop where
  B_rowTwo : ∀ k : ℕ, rows 2 (Lω (n + 1)) (Bω (n + 1) (k + 1))
  B_unique : ∀ k : ℕ, ∀ {u : Ord}, u < Bω (n + 1) (k + 1) →
    (rows 2 u (Bω (n + 1) (k + 1)) ↔ u = Lω (n + 1))
  B_no_rowOne : ∀ k : ℕ, ∀ {z : Ord}, Bω (n + 1) (k + 1) < z →
    ¬ rows 1 (Bω (n + 1) (k + 1)) z
  B_shift : ∀ k : ℕ, ∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
    (rows 1 (Bω (n + 1) k + a) (Bω (n + 1) k + b) ↔ rows 1 a b) ∧
    (rows 2 (Bω (n + 1) k + a) (Bω (n + 1) k + b) ↔ rows 2 a b)
  not_rowOne_lt_M : ∀ {u z : Ord}, Lω (n + 1) < u → u < Mω (n + 1) → Mω (n + 1) ≤ z →
    ¬ rows 1 u z
  M_rowTwo : rows 2 (Lω (n + 1)) (Mω (n + 1))
  M_unique : ∀ {u : Ord}, u < Mω (n + 1) → (rows 2 u (Mω (n + 1)) ↔ u = Lω (n + 1))
  M_rowOne_succ : rows 1 (Mω (n + 1)) (Mω (n + 1) + 1)
  M_no_rowOne_above : ∀ {z : Ord}, Mω (n + 1) + 1 < z → ¬ rows 1 (Mω (n + 1)) z
  targets_le_M : ∀ {y : Ord}, Lω (n + 1) < y → y ≤ Mω (n + 1) →
    (rows 2 (Lω (n + 1)) y ↔ (∃ k : ℕ, y = Bω (n + 1) (k + 1)) ∨ y = Mω (n + 1))
  no_rowOne_above_M1 : ∀ {u z : Ord}, Lω (n + 1) < u → u ≤ Mω (n + 1) + 1 → Mω (n + 1) + 1 < z →
    ¬ rows 1 u z
  targets_le_M1 : ∀ {y : Ord}, Lω (n + 1) < y → y ≤ Mω (n + 1) + 1 →
    (rows 2 (Lω (n + 1)) y ↔ (∃ k : ℕ, y = Bω (n + 1) (k + 1)) ∨ y = Mω (n + 1))

private theorem mStage_of_stage (hR : presents (· ≤ 2) false rows) (n : ℕ) (ih : Stage rows n) :
    MStage rows n := by
  have hB := bInner_all hR n ih
  have hL_eq : Lω (n + 1) = Tω n * ω := (Tω_mul_omega_eq_Lω_succ n).symm
  have hL_rowOne : ∀ {y : Ord}, Lω (n + 1) ≤ y → rows 1 (Lω (n + 1)) y := fun hy => by
    rw [hL_eq] at hy ⊢; exact ih.wall.mul_omega_rowOne_all hR (coreBound_le_Tω n) hy
  have hL_const : ∀ {u p q : Ord}, u < Lω (n + 1) → Lω (n + 1) ≤ p → Lω (n + 1) ≤ q →
      (rows 1 u p ↔ rows 1 u q) := fun hu hp hq => by
    rw [hL_eq] at hu hp hq; exact ih.wall.mul_omega_const_lt hR (Tω_pos n) hu hp hq
  have hL_noCross : ∀ {u z : Ord}, u < Lω (n + 1) → Lω (n + 1) ≤ z → ¬ rows 2 u z := fun hu hz => by
    rw [hL_eq] at hu hz; exact ih.wall.mul_omega_no_rowTwo_crossing hR (Tω_pos n) hu hz
  have hM_rowTwo : rows 2 (Lω (n + 1)) (Mω (n + 1)) := by
    refine rowTwo_closed hR (by decide) (by decide) (Lω_lt_Mω (n + 1)) (Mω_isSuccLimit (n + 1)) fun y hy => ?_
    obtain ⟨k, hk⟩ := exists_Bω_gt_of_lt_Mω (n + 1) hy
    exact ⟨Bω (n + 1) (k + 1), hk.trans (Bω_strictMono (n + 1) (Nat.lt_succ_self k)),
      Bω_lt_Mω (n + 1) (k + 1), (hB (k + 1)).rowTwo k (Nat.lt_succ_self k)⟩
  have hnot_lt_M : ∀ {u z : Ord}, Lω (n + 1) < u → u < Mω (n + 1) → Mω (n + 1) ≤ z → ¬ rows 1 u z := by
    intro u z hLu huM hMz
    obtain ⟨k, hk⟩ := exists_Bω_gt_of_lt_Mω (n + 1) huM
    exact (hB k).no_rowOne_above hLu hk.le ((Bω_lt_Mω (n + 1) k).trans_le hMz)
  have hM_uniq : ∀ {u : Ord}, u < Mω (n + 1) → (rows 2 u (Mω (n + 1)) ↔ u = Lω (n + 1)) := fun {u} hu => by
    constructor
    · intro h2u
      rcases lt_trichotomy u (Lω (n + 1)) with huL | rfl | hLu
      · exact absurd h2u (hL_noCross huL (Lω_lt_Mω (n + 1)).le)
      · rfl
      · exact absurd (rows2_rows1 hR h2u) (hnot_lt_M hLu hu le_rfl)
    · rintro rfl; exact hM_rowTwo
  have htargets_M : ∀ {y : Ord}, Lω (n + 1) < y → y ≤ Mω (n + 1) →
      (rows 2 (Lω (n + 1)) y ↔ (∃ k : ℕ, y = Bω (n + 1) (k + 1)) ∨ y = Mω (n + 1)) := fun {y} hLy hyM => by
    rcases hyM.eq_or_lt with rfl | hlt
    · exact iff_of_true hM_rowTwo (Or.inr rfl)
    · obtain ⟨k, hk⟩ := exists_Bω_gt_of_lt_Mω (n + 1) hlt
      rw [(hB k).targets_le hLy hk.le]
      constructor
      · rintro ⟨i, _, rfl⟩; exact Or.inl ⟨i, rfl⟩
      · rintro (⟨m, rfl⟩ | rfl)
        · exact ⟨m, Nat.lt_of_succ_lt ((Bω_strictMono (n + 1)).lt_iff_lt.1 hk), rfl⟩
        · exact absurd rfl hlt.ne
  have hM_rowOne_succ : rows 1 (Mω (n + 1)) (Mω (n + 1) + 1) := by
    rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection]
    refine ⟨(lt_add_one _).le, fun F hF => ?_⟩
    obtain ⟨k, hk⟩ := finset_lt_Bω (n + 1) (F.filter (· < Mω (n + 1))) (fun x hx => (Finset.mem_filter.1 hx).2)
    let f : Ord → Ord := fun x => if x < Mω (n + 1) then x else Bω (n + 1) (k + 1)
    refine ⟨f, fun x _ => by dsimp only [f]; split_ifs with h; exact h; exact Bω_lt_Mω (n + 1) (k + 1),
      fun x _ h => if_pos h, ?_⟩
    refine preservesPattern_of_lt hR fun x hx y hy hxy => ?_
    have hy_lt : y < Mω (n + 1) + 1 := hF y hy
    rcases lt_or_ge x (Mω (n + 1)) with hxM | hMx
    · have hxB : x < Bω (n + 1) k := hk x (Finset.mem_filter.2 ⟨hx, hxM⟩)
      rcases lt_or_ge y (Mω (n + 1)) with hyM | hMy
      · simp only [f, if_pos hxM, if_pos hyM]; exact ⟨hxy, trivial, trivial⟩
      · have hy_eq : y = Mω (n + 1) := le_antisymm (Order.lt_add_one_iff.1 hy_lt) hMy
        subst hy_eq
        simp only [f, if_pos hxM, if_neg (lt_irrefl _)]
        have hlt_B : x < Bω (n + 1) (k + 1) := hxB.trans (Bω_strictMono (n + 1) (Nat.lt_succ_self k))
        have h1 : rows 1 x (Bω (n + 1) (k + 1)) ↔ rows 1 x (Mω (n + 1)) := by
          rcases lt_trichotomy x (Lω (n + 1)) with hxL | rfl | hLx
          · exact hL_const hxL (Lω_le_Bω (n + 1) (k + 1)) (Lω_lt_Mω (n + 1)).le
          · exact iff_of_true (hL_rowOne (Lω_le_Bω (n + 1) (k + 1))) (hL_rowOne (Lω_lt_Mω (n + 1)).le)
          · exact iff_of_false
              ((hB k).no_rowOne_above hLx hxB.le (Bω_strictMono (n + 1) (Nat.lt_succ_self k)))
              (hnot_lt_M hLx hxM le_rfl)
        have h2 : rows 2 x (Bω (n + 1) (k + 1)) ↔ rows 2 x (Mω (n + 1)) := by
          rw [(hB (k + 1)).unique k (Nat.lt_succ_self k) hlt_B, hM_uniq hxM]
        exact ⟨hlt_B, h1, h2⟩
    · have hx_eq : x = Mω (n + 1) := le_antisymm (Order.lt_add_one_iff.1 (hxy.trans hy_lt)) hMx
      have hy_eq : y = Mω (n + 1) := le_antisymm (Order.lt_add_one_iff.1 hy_lt) (hMx.trans hxy.le)
      exact absurd (hx_eq.trans hy_eq.symm) hxy.ne
  have hM_no_rowOne_above : ∀ {z : Ord}, Mω (n + 1) + 1 < z → ¬ rows 1 (Mω (n + 1)) z := by
    intro z hz h1
    rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection] at h1
    let F : Finset Ord := {Lω (n + 1), Mω (n + 1), Mω (n + 1) + 1}
    have hF : ∀ x ∈ F, x < z := by
      intro x hx
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ((Lω_lt_Mω (n + 1)).trans (lt_add_one _)).trans hz
      · exact (lt_add_one _).trans hz
      · exact hz
    obtain ⟨f, hmaps, hfix, hpres⟩ := h1.2 F hF
    have hL_mem : Lω (n + 1) ∈ F := by simp [F]
    have hM_mem : Mω (n + 1) ∈ F := by simp [F]
    have hM1_mem : Mω (n + 1) + 1 ∈ F := by simp [F]
    have huM : f (Mω (n + 1)) < Mω (n + 1) := hmaps _ hM_mem
    have hLu : Lω (n + 1) < f (Mω (n + 1)) := by
      have hlt := (hpres.2.1 _ hL_mem _ hM_mem).2 (Lω_lt_Mω (n + 1))
      rwa [hfix _ hL_mem (Lω_lt_Mω (n + 1))] at hlt
    have huv : f (Mω (n + 1)) < f (Mω (n + 1) + 1) :=
      (hpres.2.1 _ hM_mem _ hM1_mem).2 (lt_add_one _)
    have h2Lu : rows 2 (Lω (n + 1)) (f (Mω (n + 1))) := by
      have hr := (hpres.2.2.2 _ hL_mem _ hM_mem).2 ((RnWilken313.agree hR).2 ▸ hM_rowTwo)
      rw [hfix _ hL_mem (Lω_lt_Mω (n + 1)), ← (RnWilken313.agree hR).2] at hr
      exact hr
    have h1uv : rows 1 (f (Mω (n + 1))) (f (Mω (n + 1) + 1)) := by
      have hr := (hpres.2.2.1 _ hM_mem _ hM1_mem).2 ((RnWilken313.agree hR).1 ▸ hM_rowOne_succ)
      rwa [← (RnWilken313.agree hR).1] at hr
    rcases (htargets_M hLu huM.le).1 h2Lu with ⟨k, hk⟩ | hEq
    · rw [hk] at h1uv huv
      exact (hB (k + 1)).no_rowOne_target k (Nat.lt_succ_self k) huv h1uv
    · exact huM.ne hEq
  have hno_M1 : ¬ rows 2 (Lω (n + 1)) (Mω (n + 1) + 1) := by
    intro h2
    have h2w : Alexander313.Wilken.PureRelations.R2 (Lω (n + 1)) (Mω (n + 1) + 1) := by
      rwa [(RnWilken313.agree hR).2] at h2
    let F : Finset Ord := {Lω (n + 1), Mω (n + 1)}
    have hF : ∀ x ∈ F, x < Mω (n + 1) + 1 := by
      intro x hx
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Lω_lt_Mω (n + 1)).trans (lt_add_one _)
      · exact lt_add_one _
    obtain ⟨f, hcov, hlink⟩ := RnSignedCovering313.linked h2w F hF
    have hM_mem : Mω (n + 1) ∈ F := by simp [F]
    have hfM_lt : f (Mω (n + 1)) < Lω (n + 1) := hcov.1 _ hM_mem
    have h1_link : rows 1 (f (Mω (n + 1))) (Lω (n + 1)) := by
      rw [(RnWilken313.agree hR).1]
      exact hlink (Mω (n + 1)) hM_mem (Lω_lt_Mω (n + 1)).le
        (by rw [← (RnWilken313.agree hR).1]; exact hM_rowOne_succ)
    have hL_mem : Lω (n + 1) ∈ F := by simp [F]
    have hfL_lt_fM : f (Lω (n + 1)) < f (Mω (n + 1)) :=
      hcov.2.2.1 _ hL_mem _ hM_mem (Lω_lt_Mω (n + 1))
    have h2_fLfM : rows 2 (f (Lω (n + 1))) (f (Mω (n + 1))) := by
      rw [(RnWilken313.agree hR).2]
      exact hcov.2.2.2.2 _ hL_mem _ hM_mem (by rw [← (RnWilken313.agree hR).2]; exact hM_rowTwo)
    -- `f (Mω (n + 1))` has `<₁`-reach to `Lω (n + 1)` AND a proper `<₂`-predecessor `f (Lω (n + 1))`
    exact no_p3_reach_L_succ hR n ih hfL_lt_fM hfM_lt h2_fLfM h1_link
  refine
    { B_rowTwo := fun k => (hB (k + 1)).rowTwo k (Nat.lt_succ_self k)
      B_unique := fun k {u} hu => (hB (k + 1)).unique k (Nat.lt_succ_self k) hu
      B_no_rowOne := fun k {z} hz => (hB (k + 1)).no_rowOne_target k (Nat.lt_succ_self k) hz
      B_shift := fun k {a b} ha hab hb => (hB (k + 1)).block_shift k (Nat.lt_succ_self k) ha hab hb
      not_rowOne_lt_M := fun h1 h2 h3 => hnot_lt_M h1 h2 h3
      M_rowTwo := hM_rowTwo
      M_unique := fun hu => hM_uniq hu
      M_rowOne_succ := hM_rowOne_succ
      M_no_rowOne_above := fun hz => hM_no_rowOne_above hz
      targets_le_M := fun h1 h2 => htargets_M h1 h2
      no_rowOne_above_M1 := fun {u z} h1 h2 h3 => by
        rcases lt_trichotomy u (Mω (n + 1)) with hlt | rfl | hgt
        · exact hnot_lt_M h1 hlt ((lt_add_one _).trans h3).le
        · exact hM_no_rowOne_above h3
        · have heq : u = Mω (n + 1) + 1 := le_antisymm h2 (Order.add_one_le_iff.2 hgt)
          rw [heq]; exact not_rows1_succ hR h3
      targets_le_M1 := fun {y} hLy hy => by
        rcases le_or_gt y (Mω (n + 1)) with hyM | hMy
        · exact htargets_M hLy hyM
        · have heq : y = Mω (n + 1) + 1 := le_antisymm hy (Order.add_one_le_iff.2 hMy)
          subst heq
          refine iff_of_false hno_M1 ?_
          rintro (⟨k, hk⟩ | hEq)
          · exact ((Bω_lt_Mω (n + 1) (k + 1)).trans (lt_add_one _)).ne' hk
          · exact (lt_add_one (Mω (n + 1))).ne' hEq }

/-! ### 2c. Post-`P₃` `<₂`-targets `Pω (n + 1) 1, ..., Pω (n + 1) (n + 1)` -/

private theorem not_rows2_M_succ (hR : presents (· ≤ 2) false rows) (m : ℕ)
    (hnot_lt : ∀ {u z : Ord}, Lω m < u → u < Mω m → Mω m ≤ z → ¬ rows 1 u z)
    (hM1 : rows 1 (Mω m) (Mω m + 1)) : ¬ rows 2 (Mω m) (Mω m + 1) := by
  intro h2
  have h2w : Alexander313.Wilken.PureRelations.R2 (Mω m) (Mω m + 1) := by
    rwa [(RnWilken313.agree hR).2] at h2
  let F : Finset Ord := {Lω m, Mω m}
  have hF : ∀ x ∈ F, x < Mω m + 1 := by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (Lω_lt_Mω m).trans (lt_add_one _)
    · exact lt_add_one _
  obtain ⟨f, hcov, hlink⟩ := RnSignedCovering313.linked h2w F hF
  have hL_mem : Lω m ∈ F := by simp [F]
  have hM_mem : Mω m ∈ F := by simp [F]
  have hfL : f (Lω m) = Lω m := hcov.2.1 _ hL_mem (Lω_lt_Mω m)
  have hfM_lt : f (Mω m) < Mω m := hcov.1 _ hM_mem
  have hL_lt_fM : Lω m < f (Mω m) := by
    rw [← hfL]; exact hcov.2.2.1 _ hL_mem _ hM_mem (Lω_lt_Mω m)
  have h1_link : rows 1 (f (Mω m)) (Mω m) := by
    rw [(RnWilken313.agree hR).1]
    exact hlink (Mω m) hM_mem le_rfl (by rw [← (RnWilken313.agree hR).1]; exact hM1)
  exact hnot_lt hL_lt_fM hfM_lt le_rfl h1_link

private structure PInner (rows : Rows) (n j : ℕ) : Prop where
  rowTwo : ∀ r < j, rows 2 (Lω (n + 1)) (Pω (n + 1) (r + 1))
  unique : ∀ r < j, ∀ {u : Ord}, u < Pω (n + 1) (r + 1) →
    (rows 2 u (Pω (n + 1) (r + 1)) ↔ u = Lω (n + 1))
  no_rowOne_target : ∀ r < j, ∀ {z : Ord}, Pω (n + 1) (r + 1) < z →
    ¬ rows 1 (Pω (n + 1) (r + 1)) z
  block_shift : ∀ r < j, ∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
    (rows 1 (Pbase (n + 1) r + a) (Pbase (n + 1) r + b) ↔ rows 1 a b) ∧
    (rows 2 (Pbase (n + 1) r + a) (Pbase (n + 1) r + b) ↔ rows 2 a b)
  no_rowOne_above : ∀ {u z : Ord}, Lω (n + 1) < u → u ≤ Pbase (n + 1) j → Pbase (n + 1) j < z →
    ¬ rows 1 u z
  targets_le : ∀ {y : Ord}, Lω (n + 1) < y → y ≤ Pbase (n + 1) j →
    (rows 2 (Lω (n + 1)) y ↔
      (∃ k : ℕ, y = Bω (n + 1) (k + 1)) ∨ y = Mω (n + 1) ∨ (∃ r < j, y = Pω (n + 1) (r + 1)))

private theorem pInner_all (hR : presents (· ≤ 2) false rows) (n : ℕ)
    (ih_all : ∀ j ≤ n, Stage rows j) (hM : MStage rows n) :
    ∀ j ≤ n + 1, PInner rows n j := by
  have ih : Stage rows n := ih_all n le_rfl
  have hL_eq : Lω (n + 1) = Tω n * ω := (Tω_mul_omega_eq_Lω_succ n).symm
  have hL_rowOne : ∀ {y : Ord}, Lω (n + 1) ≤ y → rows 1 (Lω (n + 1)) y := fun hy => by
    rw [hL_eq] at hy ⊢; exact ih.wall.mul_omega_rowOne_all hR (coreBound_le_Tω n) hy
  have hL_const : ∀ {u p q : Ord}, u < Lω (n + 1) → Lω (n + 1) ≤ p → Lω (n + 1) ≤ q →
      (rows 1 u p ↔ rows 1 u q) := fun hu hp hq => by
    rw [hL_eq] at hu hp hq; exact ih.wall.mul_omega_const_lt hR (Tω_pos n) hu hp hq
  have hL_noCross : ∀ {u z : Ord}, u < Lω (n + 1) → Lω (n + 1) ≤ z → ¬ rows 2 u z := fun hu hz => by
    rw [hL_eq] at hu hz; exact ih.wall.mul_omega_no_rowTwo_crossing hR (Tω_pos n) hu hz
  intro j
  induction j with
  | zero =>
    intro _
    refine
      { rowTwo := fun _ h => absurd h (Nat.not_lt_zero _)
        unique := fun _ h => absurd h (Nat.not_lt_zero _)
        no_rowOne_target := fun _ h => absurd h (Nat.not_lt_zero _)
        block_shift := fun _ h => absurd h (Nat.not_lt_zero _)
        no_rowOne_above := fun h1 h2 h3 => hM.no_rowOne_above_M1 h1 h2 h3
        targets_le := fun h1 h2 => by
          rw [Pbase_zero] at h2
          rw [hM.targets_le_M1 h1 h2]
          simp }
  | succ j ihj_fn =>
    intro hj_le
    have hj_le_n : j ≤ n := Nat.le_of_succ_le_succ hj_le
    have ihj : PInner rows n j := ihj_fn (Nat.le_of_succ_le hj_le)
    have stj : Stage rows j := ih_all j hj_le_n
    let base := Pbase (n + 1) j
    let top := Pω (n + 1) (j + 1)
    have htop_eq : top = base + coreBound := (Pbase_add_coreBound (n + 1) j).symm
    have hL_le_base : Lω (n + 1) ≤ base := (Lω_lt_Pbase (n + 1) j).le
    -- (a) No `<₂`-target of `Lω (n + 1)` strictly inside `(base, top)`
    have hnoShort : ∀ y, base < y → y < top → ¬ rows 2 (Lω (n + 1)) y := by
      intro y hby hyt h2y
      let D : Set Ord := {d | base < d ∧ rows 2 (Lω (n + 1)) d}
      have hDne : D.Nonempty := ⟨y, hby, h2y⟩
      let d := sInf D
      have hd : base < d ∧ rows 2 (Lω (n + 1)) d := csInf_mem hDne
      have hdt : d < base + coreBound := by
        rw [← htop_eq]; exact (csInf_le' (s := D) ⟨hby, h2y⟩).trans_lt hyt
      have hC : ∀ u ≤ base, ∀ p q, base < p → p < d → base < q → q < d →
          (rows 1 u p ↔ rows 1 u q) ∧ (rows 2 u p ↔ rows 2 u q) := by
        intro u hu p q hbp hpd hbq hqd
        rcases lt_trichotomy u (Lω (n + 1)) with huL | rfl | hLu
        · exact ⟨hL_const huL (hL_le_base.trans hbp.le) (hL_le_base.trans hbq.le),
            iff_of_false (hL_noCross huL (hL_le_base.trans hbp.le))
              (hL_noCross huL (hL_le_base.trans hbq.le))⟩
        · exact ⟨iff_of_true (hL_rowOne (hL_le_base.trans hbp.le))
              (hL_rowOne (hL_le_base.trans hbq.le)),
            iff_of_false (fun r => hpd.not_ge (csInf_le' (s := D) ⟨hbp, r⟩))
              (fun r => hqd.not_ge (csInf_le' (s := D) ⟨hbq, r⟩))⟩
        · have np := ihj.no_rowOne_above hLu hu hbp
          have nq := ihj.no_rowOne_above hLu hu hbq
          exact ⟨iff_of_false np nq,
            iff_of_false (fun r => np (rows2_rows1 hR r)) (fun r => nq (rows2_rows1 hR r))⟩
      exact ih.wall.noShort_above hR (coreBound_le_Tω n) hd.1 hdt hC (hL_eq ▸ hd.2)
    have hno_inner2 : ∀ {d : Ord}, 0 < d → d < coreBound → ¬ rows 2 (Lω (n + 1)) (base + d) :=
      fun hd0 hdB => hnoShort _ (lt_add_of_pos_right base hd0)
        (by rw [htop_eq]; exact (add_lt_add_iff_left base).2 hdB)
    -- (b) Block shift on `(base, top)`
    have hshift_j : ∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
        (rows 1 (base + a) (base + b) ↔ rows 1 a b) ∧ (rows 2 (base + a) (base + b) ↔ rows 2 a b) := by
      intro a b ha hab hb
      refine shift_of_const_on hR ha hab fun u hu p q hp hp' hq hq' => ?_
      have hp_lt : p < top := hp'.trans_lt (by rw [htop_eq]; exact (add_lt_add_iff_left base).2 hb)
      have hq_lt : q < top := hq'.trans_lt (by rw [htop_eq]; exact (add_lt_add_iff_left base).2 hb)
      rcases lt_trichotomy u (Lω (n + 1)) with huL | rfl | hLu
      · exact ⟨hL_const huL (hL_le_base.trans hp.le) (hL_le_base.trans hq.le),
          iff_of_false (hL_noCross huL (hL_le_base.trans hp.le))
            (hL_noCross huL (hL_le_base.trans hq.le))⟩
      · exact ⟨iff_of_true (hL_rowOne (hL_le_base.trans hp.le)) (hL_rowOne (hL_le_base.trans hq.le)),
          iff_of_false (hnoShort p hp hp_lt) (hnoShort q hq hq_lt)⟩
      · exact ⟨iff_of_false (ihj.no_rowOne_above hLu hu hp) (ihj.no_rowOne_above hLu hu hq),
          iff_of_false (fun h2 => ihj.no_rowOne_above hLu hu hp (rows2_rows1 hR h2))
            (fun h2 => ihj.no_rowOne_above hLu hu hq (rows2_rows1 hR h2))⟩
    -- (c) No `<₁` from `(Lω (n + 1), top)` to `≥ top`
    have hno_rowOne_lt_top : ∀ {u z : Ord}, Lω (n + 1) < u → u < top → top ≤ z → ¬ rows 1 u z := by
      intro u z hLu hu hz
      rcases le_or_gt u base with hle | hgt
      · have hbt : base < top := by rw [htop_eq]; exact lt_add_of_pos_right base coreBound_pos
        exact ihj.no_rowOne_above hLu hle (hbt.trans_le hz)
      · exact no_rowOne_from_interior_core hR hgt (htop_eq ▸ hu) (htop_eq ▸ hz)
          (fun ha hab hb => hshift_j ha hab hb)
    -- (d) Prefix isomorphism `[Lω (n + 1), top) ≃ [Lω j, Tω j + coreBound)`
    have hΔ_base : Lω (n + 1) + (Tω j - Lω j) = base := Lω_add_Tω_sub_Lω (n + 1) j
    have hΔ_T : Lω j + (Tω j - Lω j) = Tω j := Ordinal.add_sub_cancel_of_le (Lω_lt_Tω j).le
    have hiso : ∀ {α β : Ord}, α < β → β < (Tω j - Lω j) + coreBound →
        (rows 1 (Lω (n + 1) + α) (Lω (n + 1) + β) ↔ rows 1 (Lω j + α) (Lω j + β)) ∧
        (rows 2 (Lω (n + 1) + α) (Lω (n + 1) + β) ↔ rows 2 (Lω j + α) (Lω j + β)) := by
      intro α β hαβ hβtop
      have hβ_lt_top : Lω (n + 1) + β < top := by
        rw [htop_eq, ← hΔ_base, add_assoc]; exact (add_lt_add_iff_left _).2 hβtop
      rcases eq_zero_or_pos α with rfl | hα0
      · simp only [add_zero]
        refine ⟨iff_of_true (hL_rowOne le_self_add) (stj.L_rowOne le_self_add), ?_⟩
        rcases le_or_gt β (Tω j - Lω j) with hβΔ | hΔβ
        · have hβ_le_base : Lω (n + 1) + β ≤ base := by
            rw [← hΔ_base]; exact (add_le_add_iff_left _).2 hβΔ
          rw [ihj.targets_le (lt_add_of_pos_right _ hαβ) hβ_le_base,
            stj.L_targets_iff (lt_add_of_pos_right _ hαβ)]
          constructor
          · rintro (⟨k, hk⟩ | hM | ⟨r, hr, hP⟩)
            · left; refine ⟨k, ?_⟩
              have hβeq : β = coreBound * ((k + 1 : ℕ) : Ord) := add_left_cancel hk
              rw [Bω, hβeq]
            · right; left
              have hβeq : β = coreBound * ω := add_left_cancel hM
              rw [Mω, hβeq]
            · right; right; refine ⟨⟨r, hr⟩, ?_⟩
              have hβeq : β = coreBound * (ω + ((r + 1 : ℕ) : Ord)) := by
                rw [Pω] at hP; exact add_left_cancel hP
              rw [Pω, hβeq]
          · rintro (⟨k, hk⟩ | hM | ⟨r, hP⟩)
            · left; refine ⟨k, ?_⟩
              have hβeq : β = coreBound * ((k + 1 : ℕ) : Ord) := add_left_cancel hk
              rw [Bω, hβeq]
            · right; left
              have hβeq : β = coreBound * ω := add_left_cancel hM
              rw [Mω, hβeq]
            · right; right; refine ⟨r.1, r.2, ?_⟩
              have hβeq : β = coreBound * (ω + ((r.1 + 1 : ℕ) : Ord)) := by
                rw [Pω] at hP; exact add_left_cancel hP
              rw [Pω, hβeq]
        · have hno1 : ¬ rows 2 (Lω (n + 1)) (Lω (n + 1) + β) :=
            hnoShort _ (by rw [← hΔ_base]; exact (add_lt_add_iff_left _).2 hΔβ) hβ_lt_top
          have hno2 : ¬ rows 2 (Lω j) (Lω j + β) :=
            (stj.wall (Lω j) (Lω_lt_Tω j).le).2 _ (by rw [← hΔ_T]; exact (add_lt_add_iff_left _).2 hΔβ)
          exact iff_of_false hno1 hno2
      · -- `0 < α < β < (Tω j - Lω j) + coreBound`
        rcases lt_trichotomy α (coreBound * ω) with hα_ltM | rfl | hα_gtM
        · -- `0 < α < coreBound * ω`: inside the `Bω` fork
          have h_ex : ∃ m : ℕ, α < coreBound * (m : Ord) := by
            have hmul : coreBound * ω = ⨆ m : ℕ, coreBound * (m : Ord) := by simp
            rwa [hmul, Ordinal.lt_iSup_iff] at hα_ltM
          let m := Nat.find h_ex
          have hm_lt : α < coreBound * (m : Ord) := Nat.find_spec h_ex
          have hm_pos : 0 < m := by
            by_contra hm0
            have hm' : m = 0 := Nat.eq_zero_of_not_pos hm0
            rw [hm', Nat.cast_zero, mul_zero] at hm_lt
            exact hα0.not_ge hm_lt.le
          obtain ⟨i, hi_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
          have hi_le : coreBound * (i : Ord) ≤ α :=
            le_of_not_gt (Nat.find_min h_ex (by change i < m; rw [hi_eq]; exact Nat.lt_succ_self i))
          have hi_lt : α < coreBound * ((i + 1 : ℕ) : Ord) := by
            rw [show i + 1 = m from hi_eq.symm]; exact hm_lt
          rcases hi_le.eq_or_lt with hEq | hGt
          · have hi_pos : 0 < i := by
              by_contra hi0
              have hi' : i = 0 := Nat.eq_zero_of_not_pos hi0
              rw [hi', Nat.cast_zero, mul_zero] at hEq
              exact hα0.ne hEq
            obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
            have h1L : ¬ rows 1 (Lω (n + 1) + α) (Lω (n + 1) + β) := by
              rw [← hEq]; exact hM.B_no_rowOne i' ((add_lt_add_iff_left _).2 (hEq ▸ hαβ))
            have h1R : ¬ rows 1 (Lω j + α) (Lω j + β) := by
              rw [← hEq]; exact stj.B_no_rowOne i' ((add_lt_add_iff_left _).2 (hEq ▸ hαβ))
            exact ⟨iff_of_false h1L h1R,
              iff_of_false (fun h2 => h1L (rows2_rows1 hR h2)) (fun h2 => h1R (rows2_rows1 hR h2))⟩
          · rcases lt_or_ge β (coreBound * ((i + 1 : ℕ) : Ord)) with hβ_in | hβ_out
            · let a := α - coreBound * (i : Ord)
              let b := β - coreBound * (i : Ord)
              have ha_eq : coreBound * (i : Ord) + a = α := Ordinal.add_sub_cancel_of_le hGt.le
              have hb_eq : coreBound * (i : Ord) + b = β := Ordinal.add_sub_cancel_of_le (hGt.le.trans hαβ.le)
              have ha0 : 0 < a := by rw [← add_lt_add_iff_left (coreBound * (i : Ord)), add_zero, ha_eq]; exact hGt
              have hab : a ≤ b := by rw [← add_le_add_iff_left (coreBound * (i : Ord)), ha_eq, hb_eq]; exact hαβ.le
              have hbB : b < coreBound := by
                rw [← add_lt_add_iff_left (coreBound * (i : Ord)), hb_eq, ← mul_add_one, ← Nat.cast_succ]
                exact hβ_in
              rw [← ha_eq, ← hb_eq, ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc]
              have s1 := hM.B_shift i ha0 hab hbB
              have s2 := stj.B_shift i ha0 hab hbB
              exact ⟨s1.1.trans s2.1.symm, s1.2.trans s2.2.symm⟩
            · have h1L : ¬ rows 1 (Lω (n + 1) + α) (Lω (n + 1) + β) :=
                no_rowOne_from_interior_core hR
                  ((add_lt_add_iff_left _).2 hGt)
                  (by rw [add_assoc, ← mul_add_one, ← Nat.cast_succ]; exact (add_lt_add_iff_left _).2 hi_lt)
                  (by rw [add_assoc, ← mul_add_one, ← Nat.cast_succ]; exact (add_le_add_iff_left _).2 hβ_out)
                  (fun ha hab hb => hM.B_shift i ha hab hb)
              have h1R : ¬ rows 1 (Lω j + α) (Lω j + β) :=
                no_rowOne_from_interior_core hR
                  ((add_lt_add_iff_left _).2 hGt)
                  (by rw [add_assoc, ← mul_add_one, ← Nat.cast_succ]; exact (add_lt_add_iff_left _).2 hi_lt)
                  (by rw [add_assoc, ← mul_add_one, ← Nat.cast_succ]; exact (add_le_add_iff_left _).2 hβ_out)
                  (fun ha hab hb => stj.B_shift i ha hab hb)
              exact ⟨iff_of_false h1L h1R,
                iff_of_false (fun h2 => h1L (rows2_rows1 hR h2)) (fun h2 => h1R (rows2_rows1 hR h2))⟩
        · -- `α = coreBound * ω`, i.e., `Mω`
          rcases (Order.add_one_le_iff.2 hαβ).eq_or_lt with hβ1 | hβgt
          · rw [← hβ1, ← add_assoc, ← add_assoc]
            change (rows 1 (Mω (n + 1)) (Mω (n + 1) + 1) ↔ rows 1 (Mω j) (Mω j + 1)) ∧
              (rows 2 (Mω (n + 1)) (Mω (n + 1) + 1) ↔ rows 2 (Mω j) (Mω j + 1))
            exact ⟨iff_of_true hM.M_rowOne_succ stj.M_rowOne_succ,
              iff_of_false
                (not_rows2_M_succ hR (n + 1) hM.not_rowOne_lt_M hM.M_rowOne_succ)
                (not_rows2_M_succ hR j stj.not_rowOne_lt_M stj.M_rowOne_succ)⟩
          · have h1L : ¬ rows 1 (Lω (n + 1) + coreBound * ω) (Lω (n + 1) + β) :=
              hM.M_no_rowOne_above (by rw [Mω, add_assoc]; exact (add_lt_add_iff_left _).2 hβgt)
            have h1R : ¬ rows 1 (Lω j + coreBound * ω) (Lω j + β) :=
              stj.M_no_rowOne_above (by rw [Mω, add_assoc]; exact (add_lt_add_iff_left _).2 hβgt)
            exact ⟨iff_of_false h1L h1R,
              iff_of_false (fun h2 => h1L (rows2_rows1 hR h2)) (fun h2 => h1R (rows2_rows1 hR h2))⟩
        · -- `coreBound * ω < α`: at `Mω + 1` or inside a post-`P₃` block `(Pbase _ r, Pω _ (r + 1))`
          rcases (Order.add_one_le_iff.2 hα_gtM).eq_or_lt with hα1 | hα_gt1
          · rw [← hα1, ← add_assoc, ← add_assoc]
            have h1L : ¬ rows 1 (Mω (n + 1) + 1) (Lω (n + 1) + β) :=
              not_rows1_succ hR (by rw [Mω, add_assoc]; exact (add_lt_add_iff_left _).2 (hα1 ▸ hαβ))
            have h1R : ¬ rows 1 (Mω j + 1) (Lω j + β) :=
              not_rows1_succ hR (by rw [Mω, add_assoc]; exact (add_lt_add_iff_left _).2 (hα1 ▸ hαβ))
            exact ⟨iff_of_false h1L h1R,
              iff_of_false (fun h2 => h1L (rows2_rows1 hR h2)) (fun h2 => h1R (rows2_rows1 hR h2))⟩
          · -- `coreBound * ω + 1 < α < β < (Tω j - Lω j) + coreBound`
            -- Locate `r ≤ j` such that `Pbase _ r ≤ Lω _ + α < Pω _ (r + 1)`
            have hα_lt_top : Lω (n + 1) + α < Pω (n + 1) (j + 1) :=
              ((add_lt_add_iff_left _).2 hαβ).trans hβ_lt_top
            have h_ex : ∃ m : ℕ, Lω (n + 1) + α < Pω (n + 1) m := ⟨j + 1, hα_lt_top⟩
            let m := Nat.find h_ex
            have hm_lt : Lω (n + 1) + α < Pω (n + 1) m := Nat.find_spec h_ex
            have hm_pos : 0 < m := by
              by_contra hm0
              have hm' : m = 0 := Nat.eq_zero_of_not_pos hm0
              rw [hm', Pω_zero, Mω, add_assoc] at hm_lt
              exact hα_gt1.not_ge ((add_lt_add_iff_left _).1 hm_lt).le
            obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
            have hr_lt_P : Lω (n + 1) + α < Pω (n + 1) (r + 1) := by
              rw [show r + 1 = m from hr_eq.symm]; exact hm_lt
            have hr_le_P : Pω (n + 1) r ≤ Lω (n + 1) + α :=
              le_of_not_gt (Nat.find_min h_ex (by change r < m; rw [hr_eq]; exact Nat.lt_succ_self r))
            have hr_le_base : Pbase (n + 1) r ≤ Lω (n + 1) + α := by
              cases r with
              | zero =>
                rw [Pbase_zero, Mω, add_assoc]
                exact (add_le_add_iff_left _).2 hα_gt1.le
              | succ r' => exact hr_le_P
            have hr_le_j : r ≤ j := by
              have hlt : Pω (n + 1) r < Pω (n + 1) (j + 1) := hr_le_P.trans_lt hα_lt_top
              exact Nat.lt_succ_iff.1 ((Pω_strictMono (n + 1)).lt_iff_lt.1 hlt)
            rcases hr_le_base.eq_or_lt with hEq | hGt
            · -- `Lω (n + 1) + α = Pbase (n + 1) r`, so `r ≥ 1` (since `coreBound * ω + 1 < α`)
              have hr_pos : 0 < r := by
                by_contra hr0
                have hr' : r = 0 := Nat.eq_zero_of_not_pos hr0
                rw [hr', Pbase_zero, Mω, add_assoc] at hEq
                exact hα_gt1.ne (add_left_cancel hEq)
              obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
              have hr'_lt_j : r' < j := Nat.lt_of_succ_le hr_le_j
              have hα_eq_r : α = coreBound * (ω + ((r' + 1 : ℕ) : Ord)) := by
                rw [Pbase_succ, Pω] at hEq; exact (add_left_cancel hEq).symm
              have h1L : ¬ rows 1 (Lω (n + 1) + α) (Lω (n + 1) + β) := by
                rw [← hEq]
                exact ihj.no_rowOne_target r' hr'_lt_j
                  (by rw [Pbase_succ] at hEq; rw [hEq]; exact (add_lt_add_iff_left _).2 hαβ)
              have h1R : ¬ rows 1 (Lω j + α) (Lω j + β) := by
                have hR_eq : Lω j + α = Pω j (r' + 1) := by rw [hα_eq_r, Pω]
                rw [hR_eq]
                exact stj.P_no_rowOne ⟨r', hr'_lt_j⟩ (by rw [← hR_eq]; exact (add_lt_add_iff_left _).2 hαβ)
              exact ⟨iff_of_false h1L h1R,
                iff_of_false (fun h2 => h1L (rows2_rows1 hR h2)) (fun h2 => h1R (rows2_rows1 hR h2))⟩
            · -- `Pbase (n + 1) r < Lω (n + 1) + α < Pω (n + 1) (r + 1)`
              have hbase_sub : Pbase (n + 1) r = Lω (n + 1) + (Tω r - Lω r) := (Lω_add_Tω_sub_Lω (n + 1) r).symm
              have hbase_j : Pbase j r = Lω j + (Tω r - Lω r) := (Lω_add_Tω_sub_Lω j r).symm
              have hα_gt_Δr : Tω r - Lω r < α := by
                rw [hbase_sub] at hGt; exact (add_lt_add_iff_left _).1 hGt
              have hα_lt_ΔrB : α < (Tω r - Lω r) + coreBound := by
                rw [← Pbase_add_coreBound, hbase_sub, add_assoc] at hr_lt_P
                exact (add_lt_add_iff_left _).1 hr_lt_P
              rcases lt_or_ge β ((Tω r - Lω r) + coreBound) with hβ_in | hβ_out
              · let a := α - (Tω r - Lω r)
                let b := β - (Tω r - Lω r)
                have ha_eq : (Tω r - Lω r) + a = α := Ordinal.add_sub_cancel_of_le hα_gt_Δr.le
                have hb_eq : (Tω r - Lω r) + b = β := Ordinal.add_sub_cancel_of_le (hα_gt_Δr.le.trans hαβ.le)
                have ha0 : 0 < a := by rw [← add_lt_add_iff_left (Tω r - Lω r), add_zero, ha_eq]; exact hα_gt_Δr
                have hab : a ≤ b := by rw [← add_le_add_iff_left (Tω r - Lω r), ha_eq, hb_eq]; exact hαβ.le
                have hbB : b < coreBound := by rw [← add_lt_add_iff_left (Tω r - Lω r), hb_eq]; exact hβ_in
                have hL1_a : Lω (n + 1) + α = Pbase (n + 1) r + a := by rw [← ha_eq, ← add_assoc, ← hbase_sub]
                have hL1_b : Lω (n + 1) + β = Pbase (n + 1) r + b := by rw [← hb_eq, ← add_assoc, ← hbase_sub]
                have hLj_a : Lω j + α = Pbase j r + a := by rw [← ha_eq, ← add_assoc, ← hbase_j]
                have hLj_b : Lω j + β = Pbase j r + b := by rw [← hb_eq, ← add_assoc, ← hbase_j]
                rw [hL1_a, hL1_b, hLj_a, hLj_b]
                have s1 : (rows 1 (Pbase (n + 1) r + a) (Pbase (n + 1) r + b) ↔ rows 1 a b) ∧
                    (rows 2 (Pbase (n + 1) r + a) (Pbase (n + 1) r + b) ↔ rows 2 a b) := by
                  rcases hr_le_j.lt_or_eq with hrlt | hreq
                  · exact ihj.block_shift r hrlt ha0 hab hbB
                  · rw [hreq]; exact hshift_j ha0 hab hbB
                have s2 : (rows 1 (Pbase j r + a) (Pbase j r + b) ↔ rows 1 a b) ∧
                    (rows 2 (Pbase j r + a) (Pbase j r + b) ↔ rows 2 a b) := by
                  rcases hr_le_j.lt_or_eq with hrlt | hreq
                  · exact stj.P_shift ⟨r, hrlt⟩ ha0 hab hbB
                  · rw [hreq]
                    have hPj : Pbase j j = Tω j := by
                      cases j with
                      | zero => rfl
                      | succ j' => rfl
                    rw [hPj]
                    exact stj.wall.shift hR ha0 hab
                exact ⟨s1.1.trans s2.1.symm, s1.2.trans s2.2.symm⟩
              · have h1L : ¬ rows 1 (Lω (n + 1) + α) (Lω (n + 1) + β) :=
                  no_rowOne_from_interior_core hR hGt
                    (by rw [Pbase_add_coreBound]; exact hr_lt_P)
                    (by rw [hbase_sub, add_assoc]; exact (add_le_add_iff_left _).2 hβ_out)
                    (fun ha hab hb => by
                      rcases hr_le_j.lt_or_eq with hrlt | hreq
                      · exact ihj.block_shift r hrlt ha hab hb
                      · rw [hreq]; exact hshift_j ha hab hb)
                have h1R : ¬ rows 1 (Lω j + α) (Lω j + β) :=
                  no_rowOne_from_interior_core (base := Pbase j r) hR
                    (by rw [hbase_j]; exact (add_lt_add_iff_left _).2 hα_gt_Δr)
                    (by rw [hbase_j, add_assoc]; exact (add_lt_add_iff_left _).2 hα_lt_ΔrB)
                    (by rw [hbase_j, add_assoc]; exact (add_le_add_iff_left _).2 hβ_out)
                    (fun ha hab hb => by
                      rcases hr_le_j.lt_or_eq with hrlt | hreq
                      · exact stj.P_shift ⟨r, hrlt⟩ ha hab hb
                      · rw [hreq]
                        have hPj : Pbase j j = Tω j := rfl
                        rw [hPj]
                        exact stj.wall.shift hR ha hab)
                exact ⟨iff_of_false h1L h1R,
                  iff_of_false (fun h2 => h1L (rows2_rows1 hR h2)) (fun h2 => h1R (rows2_rows1 hR h2))⟩
    -- (e) Prove `rows 2 (Lω (n + 1)) top` via `rowTwo_of_shiftWall_prefix` with `L' = Lω j`, `T' = Tω j`
    have h2_top : rows 2 (Lω (n + 1)) top := by
      have hTj_le : Tω j ≤ Tω n := Tω_strictMono.monotone hj_le_n
      have hres := rowTwo_of_shiftWall_prefix hR ih.wall (coreBound_le_Tω n)
        (Lω_pos j) (Lω_lt_Tω j).le hTj_le stj.wall
        (fun hy => stj.L_rowOne hy)
        (fun hu hp hq => stj.L_const_lt hu hp hq)
        (fun hu hz => stj.L_no_rowTwo_crossing hu hz)
        (fun h1 h2 h3 => stj.no_rowOne_above_T h1 h2 h3)
        (fun h1 h2 h3 => by
          rw [← hL_eq] at h1; rw [← hL_eq, hΔ_base] at h2 h3; exact ihj.no_rowOne_above h1 h2 h3)
        (fun hd0 hdB => by rw [← hL_eq, hΔ_base]; exact hno_inner2 hd0 hdB)
        (fun ha hab hb => by rw [← hL_eq, hΔ_base]; exact hshift_j ha hab hb)
        (fun h1 h2 => by rw [← hL_eq]; exact hiso h1 h2)
      rw [← hL_eq, hΔ_base, ← htop_eq] at hres
      exact hres
    -- (f) `top` has unique `<₂`-predecessor `Lω (n + 1)` and no proper `<₁`-successor
    have huniq_top : ∀ {u : Ord}, u < top → (rows 2 u top ↔ u = Lω (n + 1)) := fun {u} hu => by
      constructor
      · intro h2u
        rcases lt_trichotomy u (Lω (n + 1)) with huL | rfl | hLu
        · exact absurd h2u (hL_noCross huL ((Lω_lt_Mω (n + 1)).trans (Mω_lt_Pω (n + 1) (j + 1))).le)
        · rfl
        · exact absurd (rows2_rows1 hR h2u) (hno_rowOne_lt_top hLu hu le_rfl)
      · rintro rfl; exact h2_top
    have hno_rowOne_top : ∀ {z : Ord}, top < z → ¬ rows 1 top z := fun {z} hz h1 => by
      rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection] at h1
      let F : Finset Ord := {Lω (n + 1), base, top}
      have hbase_top : base < top := by rw [htop_eq]; exact lt_add_of_pos_right base coreBound_pos
      have hL_top : Lω (n + 1) < top := hL_le_base.trans_lt hbase_top
      have hF : ∀ x ∈ F, x < z := by
        intro x hx
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hL_top.trans hz
        · exact hbase_top.trans hz
        · exact hz
      obtain ⟨f, hmaps, hfix, hpres⟩ := h1.2 F hF
      have hL_mem : Lω (n + 1) ∈ F := by simp [F]
      have hbase_mem : base ∈ F := by simp [F]
      have htop_mem : top ∈ F := by simp [F]
      have hz_top : f top < top := hmaps top htop_mem
      have hbase_lt_z : base < f top := by
        have hlt := (hpres.2.1 base hbase_mem top htop_mem).2 hbase_top
        rwa [hfix base hbase_mem hbase_top] at hlt
      have h2z : rows 2 (Lω (n + 1)) (f top) := by
        have hr := (hpres.2.2.2 _ hL_mem _ htop_mem).2 ((RnWilken313.agree hR).2 ▸ h2_top)
        rw [hfix _ hL_mem hL_top, ← (RnWilken313.agree hR).2] at hr
        exact hr
      exact hnoShort (f top) hbase_lt_z hz_top h2z
    -- Package `PInner rows n (j + 1)`
    refine
      { rowTwo := fun r hr => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hlt | rfl
          · exact ihj.rowTwo r hlt
          · exact h2_top
        unique := fun r hr {u} hu => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hlt | rfl
          · exact ihj.unique r hlt hu
          · exact huniq_top hu
        no_rowOne_target := fun r hr {z} hz => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hlt | rfl
          · exact ihj.no_rowOne_target r hlt hz
          · exact hno_rowOne_top hz
        block_shift := fun r hr {a b} ha hab hb => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hlt | rfl
          · exact ihj.block_shift r hlt ha hab hb
          · exact hshift_j ha hab hb
        no_rowOne_above := fun {u z} hLu hu hz => by
          rw [Pbase_succ] at hu hz
          rcases hu.lt_or_eq with hlt | rfl
          · exact hno_rowOne_lt_top hLu hlt hz.le
          · exact hno_rowOne_top hz
        targets_le := fun {y} hLy hy => by
          rw [Pbase_succ] at hy
          rcases le_or_gt y base with hyb | hby
          · rw [ihj.targets_le hLy hyb]
            constructor
            · rintro (hB | hM | ⟨r, hr, rfl⟩)
              · exact Or.inl hB
              · exact Or.inr (Or.inl hM)
              · exact Or.inr (Or.inr ⟨r, hr.trans (Nat.lt_succ_self j), rfl⟩)
            · rintro (hB | hM | ⟨r, hr, rfl⟩)
              · exact Or.inl hB
              · exact Or.inr (Or.inl hM)
              · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hlt | heq
                · exact Or.inr (Or.inr ⟨r, hlt, rfl⟩)
                · rw [heq] at hyb
                  have hbt : base < top := by rw [htop_eq]; exact lt_add_of_pos_right base coreBound_pos
                  exact absurd hyb hbt.not_ge
          · rcases hy.lt_or_eq with hlt | rfl
            · refine iff_of_false (hnoShort y hby hlt) ?_
              rintro (⟨k, rfl⟩ | rfl | ⟨r, hr, rfl⟩)
              · exact hby.not_ge ((Bω_lt_Mω (n + 1) (k + 1)).le.trans
                  ((lt_add_one _).le.trans (Mω_add_one_le_Pbase (n + 1) j)))
              · exact hby.not_ge ((lt_add_one _).le.trans (Mω_add_one_le_Pbase (n + 1) j))
              · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hrlt | heq
                · have hle : Pω (n + 1) (r + 1) ≤ base := by
                    cases j with
                    | zero => exact absurd hrlt (Nat.not_lt_zero _)
                    | succ j' => exact (Pω_strictMono (n + 1)).monotone hrlt
                  exact hby.not_ge hle
                · exact lt_irrefl _ (heq ▸ hlt)
            · exact iff_of_true h2_top (Or.inr (Or.inr ⟨j, Nat.lt_succ_self j, rfl⟩)) }

/-! ### 2d. Closing `Stage rows (n + 1)` and strong induction for all `n : ℕ` -/

private theorem no_postP3_below_L_succ (hR : presents (· ≤ 2) false rows) (n : ℕ)
    (ih : Stage rows n) {u : Ord} (hu : u < Lω (n + 1)) (h1 : rows 1 u (Lω (n + 1))) :
    ¬ PostP3Fork rows (n + 1) u := by
  intro hp3
  have hL_eq : Lω (n + 1) = Tω n * ω := (Tω_mul_omega_eq_Lω_succ n).symm
  have hT_lt_L : Tω n < Lω (n + 1) := by
    rw [hL_eq]
    simpa [mul_one] using mul_nat_lt_mul_omega (Tω_pos n) 1
  rcases le_or_gt u (Tω n) with huT | hTu
  · have h1T : rows 1 u (Tω n + 1) :=
      rows1_between hR (huT.trans (lt_add_one _).le) (Order.add_one_le_iff.2 hT_lt_L) h1
    exact ih.no_postP3 huT h1T hp3
  · have hu' : u < Tω n * ω := by rwa [← hL_eq]
    obtain ⟨k, hku, huk⟩ := exists_block_of_lt_mul_omega hu'
    have hk0 : 0 < k := by
      by_contra hk
      have hk' : k = 0 := Nat.eq_zero_of_not_pos hk
      subst hk'
      simp only [zero_add, Nat.cast_one, mul_one] at huk
      exact hTu.not_ge huk.le
    rcases hp3 with ⟨m, s, hum, hms, h2m, h1s, g, hg_mono, hg⟩
    rcases hku.eq_or_lt with hku_eq | hku_lt
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
      have hu_eq : Tω n * (j : Ord) + Tω n = u := by
        rw [← hku_eq, Nat.cast_succ, mul_add_one]
      have h1T' : rows 1 (Tω n * (j : Ord) + Tω n) (Tω n * (j : Ord) + (Tω n + 1)) := by
        rw [← add_assoc, hu_eq]
        exact rows1_between hR (lt_add_one u).le (Order.add_one_le_iff.2 hu) h1
      have h1T : rows 1 (Tω n) (Tω n + 1) :=
        (ih.wall.mul_nat_shift hR j (Tω_pos n) (lt_add_one _).le).1.1 h1T'
      have hm_gt : Tω n * (j : Ord) < m := (le_self_add.trans_eq hu_eq).trans_lt hum
      have hs_gt : Tω n * (j : Ord) < s := hm_gt.trans hms
      let m' := m - Tω n * (j : Ord)
      let s' := s - Tω n * (j : Ord)
      have hm_eq : Tω n * (j : Ord) + m' = m := Ordinal.add_sub_cancel_of_le hm_gt.le
      have hs_eq : Tω n * (j : Ord) + s' = s := Ordinal.add_sub_cancel_of_le hs_gt.le
      have hTm' : Tω n < m' := by
        rw [← add_lt_add_iff_left (Tω n * (j : Ord)), hu_eq, hm_eq]; exact hum
      have hm's' : m' < s' := by
        rw [← add_lt_add_iff_left (Tω n * (j : Ord)), hm_eq, hs_eq]; exact hms
      have h2m' : rows 2 (Tω n) m' :=
        (ih.wall.mul_nat_shift hR j (Tω_pos n) hTm'.le).2.1 (by rwa [hu_eq, hm_eq])
      have h1s' : rows 1 m' s' :=
        (ih.wall.mul_nat_shift hR j ((Tω_pos n).trans hTm') hm's'.le).1.1 (by rwa [hm_eq, hs_eq])
      let g' : Fin (n + 1) → Ord := fun r => g r - Tω n * (j : Ord)
      have hg_gt : ∀ r, Tω n * (j : Ord) < g r := fun r => hs_gt.trans (hg r).1
      have hg_eq : ∀ r, Tω n * (j : Ord) + g' r = g r := fun r =>
        Ordinal.add_sub_cancel_of_le (hg_gt r).le
      have hg'_mono : StrictMono g' := fun r₁ r₂ hr => by
        rw [← add_lt_add_iff_left (Tω n * (j : Ord)), hg_eq r₁, hg_eq r₂]
        exact hg_mono hr
      have hg' : ∀ r, s' < g' r ∧ rows 2 (Tω n) (g' r) := fun r => by
        have hsr : s' < g' r := by
          rw [← add_lt_add_iff_left (Tω n * (j : Ord)), hs_eq, hg_eq r]; exact (hg r).1
        have h2r : rows 2 (Tω n) (g' r) :=
          (ih.wall.mul_nat_shift hR j (Tω_pos n) (hTm'.trans (hm's'.trans hsr)).le).2.1
            (by rw [hu_eq, hg_eq r]; exact (hg r).2)
        exact ⟨hsr, h2r⟩
      exact ih.no_postP3 le_rfl h1T ⟨m', s', hTm', hm's', h2m', h1s', g', hg'_mono, hg'⟩
    · let u' := u - Tω n * (k : Ord)
      have hu_eq : Tω n * (k : Ord) + u' = u := Ordinal.add_sub_cancel_of_le hku_lt.le
      have hu'_pos : 0 < u' := by
        rw [← add_lt_add_iff_left (Tω n * (k : Ord)), add_zero, hu_eq]; exact hku_lt
      have hu'_lt : u' < Tω n := by
        rw [← add_lt_add_iff_left (Tω n * (k : Ord)), hu_eq, ← mul_add_one, ← Nat.cast_succ]
        exact huk
      have htop_le : Tω n * (k : Ord) + (Tω n + 1) ≤ Lω (n + 1) := by
        rw [← add_assoc, ← mul_add_one, ← Nat.cast_succ]
        exact Order.add_one_le_iff.2 (by rw [hL_eq]; exact mul_nat_lt_mul_omega (Tω_pos n) (k + 1))
      have h1T' : rows 1 (Tω n * (k : Ord) + u') (Tω n * (k : Ord) + (Tω n + 1)) := by
        rw [hu_eq]
        exact rows1_between hR
          (by rw [← hu_eq]; exact (add_le_add_iff_left _).2 (hu'_lt.le.trans (lt_add_one _).le))
          htop_le h1
      have h1T : rows 1 u' (Tω n + 1) :=
        (ih.wall.mul_nat_shift hR k hu'_pos (hu'_lt.le.trans (lt_add_one _).le)).1.1 h1T'
      have hm_gt : Tω n * (k : Ord) < m := hku_lt.trans hum
      have hs_gt : Tω n * (k : Ord) < s := hm_gt.trans hms
      let m' := m - Tω n * (k : Ord)
      let s' := s - Tω n * (k : Ord)
      have hm_eq : Tω n * (k : Ord) + m' = m := Ordinal.add_sub_cancel_of_le hm_gt.le
      have hs_eq : Tω n * (k : Ord) + s' = s := Ordinal.add_sub_cancel_of_le hs_gt.le
      have hu'm' : u' < m' := by
        rw [← add_lt_add_iff_left (Tω n * (k : Ord)), hu_eq, hm_eq]; exact hum
      have hm's' : m' < s' := by
        rw [← add_lt_add_iff_left (Tω n * (k : Ord)), hm_eq, hs_eq]; exact hms
      have h2m' : rows 2 u' m' :=
        (ih.wall.mul_nat_shift hR k hu'_pos hu'm'.le).2.1 (by rwa [hu_eq, hm_eq])
      have h1s' : rows 1 m' s' :=
        (ih.wall.mul_nat_shift hR k (hu'_pos.trans hu'm') hm's'.le).1.1 (by rwa [hm_eq, hs_eq])
      let g' : Fin (n + 1) → Ord := fun r => g r - Tω n * (k : Ord)
      have hg_gt : ∀ r, Tω n * (k : Ord) < g r := fun r => hs_gt.trans (hg r).1
      have hg_eq : ∀ r, Tω n * (k : Ord) + g' r = g r := fun r =>
        Ordinal.add_sub_cancel_of_le (hg_gt r).le
      have hg'_mono : StrictMono g' := fun r₁ r₂ hr => by
        rw [← add_lt_add_iff_left (Tω n * (k : Ord)), hg_eq r₁, hg_eq r₂]
        exact hg_mono hr
      have hg' : ∀ r, s' < g' r ∧ rows 2 u' (g' r) := fun r => by
        have hsr : s' < g' r := by
          rw [← add_lt_add_iff_left (Tω n * (k : Ord)), hs_eq, hg_eq r]; exact (hg r).1
        have h2r : rows 2 u' (g' r) :=
          (ih.wall.mul_nat_shift hR k hu'_pos (hu'm'.trans (hm's'.trans hsr)).le).2.1
            (by rw [hu_eq, hg_eq r]; exact (hg r).2)
        exact ⟨hsr, h2r⟩
      exact ih.no_postP3 hu'_lt.le h1T ⟨m', s', hu'm', hm's', h2m', h1s', g', hg'_mono, hg'⟩

private theorem stage_succ (hR : presents (· ≤ 2) false rows) (n : ℕ)
    (ih_all : ∀ m ≤ n, Stage rows m) : Stage rows (n + 1) := by
  have ih : Stage rows n := ih_all n le_rfl
  have hL_eq : Lω (n + 1) = Tω n * ω := (Tω_mul_omega_eq_Lω_succ n).symm
  have hL_rowOne : ∀ {y : Ord}, Lω (n + 1) ≤ y → rows 1 (Lω (n + 1)) y := fun {y} hy => by
    rw [hL_eq] at hy ⊢; exact ih.wall.mul_omega_rowOne_all hR (coreBound_le_Tω n) hy
  have hL_const : ∀ {u p q : Ord}, u < Lω (n + 1) → Lω (n + 1) ≤ p → Lω (n + 1) ≤ q →
      (rows 1 u p ↔ rows 1 u q) := fun hu hp hq => by
    rw [hL_eq] at hu hp hq; exact ih.wall.mul_omega_const_lt hR (Tω_pos n) hu hp hq
  have hL_noCross : ∀ {u z : Ord}, u < Lω (n + 1) → Lω (n + 1) ≤ z → ¬ rows 2 u z := fun hu hz => by
    rw [hL_eq] at hu hz; exact ih.wall.mul_omega_no_rowTwo_crossing hR (Tω_pos n) hu hz
  have hM : MStage rows n := mStage_of_stage hR n ih
  have hP : PInner rows n (n + 1) := pInner_all hR n ih_all hM (n + 1) le_rfl
  have hPbase_top : Pbase (n + 1) (n + 1) = Tω (n + 1) := rfl
  -- (1) Global `<₂`-target upper bound: no `<₂`-target of `Lω (n + 1)` strictly above `Tω (n + 1)`
  have hL_not_rowTwo_above_T : ∀ {z : Ord}, Tω (n + 1) < z → ¬ rows 2 (Lω (n + 1)) z := by
    intro z hz h2
    have h2w : Alexander313.Wilken.PureRelations.R2 (Lω (n + 1)) z := by
      rwa [← (RnWilken313.agree hR).2]
    let FP : Finset Ord := (Finset.univ : Finset (Fin (n + 1))).image (fun r => Pω (n + 1) (r.1 + 1))
    let F : Finset Ord := {Lω (n + 1), Mω (n + 1), Mω (n + 1) + 1} ∪ FP
    have hF : ∀ x ∈ F, x < z := by
      intro x hx
      simp only [F, FP, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with (rfl | rfl | rfl) | ⟨r, rfl⟩
      · exact (Lω_lt_Tω (n + 1)).trans hz
      · exact ((lt_add_one _).trans_le (Mω_add_one_le_Pbase (n + 1) (n + 1))).trans hz
      · exact (Mω_add_one_le_Pbase (n + 1) (n + 1)).trans_lt hz
      · exact ((Pω_strictMono (n + 1)).monotone (Nat.succ_le_of_lt r.2)).trans_lt hz
    obtain ⟨f, hf_cov, hf_link⟩ := RnSignedCovering313.linked h2w F hF
    have hL_in : Lω (n + 1) ∈ F := by simp [F]
    have hM_in : Mω (n + 1) ∈ F := by simp [F]
    have hS_in : Mω (n + 1) + 1 ∈ F := by simp [F]
    have hP_in : ∀ r : Fin (n + 1), Pω (n + 1) (r.1 + 1) ∈ F := fun r => by
      simp only [F, FP, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨r, rfl⟩
    have hfL_lt : f (Lω (n + 1)) < Lω (n + 1) := hf_cov.1 _ hL_in
    have h1L : rows 1 (f (Lω (n + 1))) (Lω (n + 1)) := by
      rw [(RnWilken313.agree hR).1]
      exact hf_link _ hL_in le_rfl
        (by rw [← (RnWilken313.agree hR).1]; exact hL_rowOne ((Lω_lt_Tω (n + 1)).trans hz).le)
    have hfL_lt_M : f (Lω (n + 1)) < f (Mω (n + 1)) :=
      hf_cov.2.2.1 _ hL_in _ hM_in (Lω_lt_Mω (n + 1))
    have hfM_lt_S : f (Mω (n + 1)) < f (Mω (n + 1) + 1) :=
      hf_cov.2.2.1 _ hM_in _ hS_in (lt_add_one _)
    have h2LM : rows 2 (f (Lω (n + 1))) (f (Mω (n + 1))) := by
      rw [(RnWilken313.agree hR).2]
      exact hf_cov.2.2.2.2 _ hL_in _ hM_in (by rw [← (RnWilken313.agree hR).2]; exact hM.M_rowTwo)
    have h1MS : rows 1 (f (Mω (n + 1))) (f (Mω (n + 1) + 1)) := by
      rw [(RnWilken313.agree hR).1]
      exact hf_cov.2.2.2.1 _ hM_in _ hS_in (by rw [← (RnWilken313.agree hR).1]; exact hM.M_rowOne_succ)
    let g : Fin (n + 1) → Ord := fun r => f (Pω (n + 1) (r.1 + 1))
    have hg_mono : StrictMono g := fun r₁ r₂ hr =>
      hf_cov.2.2.1 _ (hP_in r₁) _ (hP_in r₂)
        (Pω_strictMono (n + 1) (Nat.succ_lt_succ hr))
    have hg : ∀ r : Fin (n + 1), f (Mω (n + 1) + 1) < g r ∧ rows 2 (f (Lω (n + 1))) (g r) := fun r => by
      have hS_lt_P : Mω (n + 1) + 1 < Pω (n + 1) (r.1 + 1) :=
        Pω_strictMono (n + 1) (Nat.succ_pos r.1)
      refine ⟨hf_cov.2.2.1 _ hS_in _ (hP_in r) hS_lt_P, ?_⟩
      rw [(RnWilken313.agree hR).2]
      exact hf_cov.2.2.2.2 _ hL_in _ (hP_in r)
        (by rw [← (RnWilken313.agree hR).2]; exact hP.rowTwo r.1 r.2)
    exact no_postP3_below_L_succ hR n ih hfL_lt h1L
      ⟨f (Mω (n + 1)), f (Mω (n + 1) + 1), hfL_lt_M, hfM_lt_S, h2LM, h1MS, g, hg_mono, hg⟩
  -- (2) Global `<₂`-target classification for `Lω (n + 1)`
  have hL_targets_iff : ∀ {y : Ord}, Lω (n + 1) < y →
      (rows 2 (Lω (n + 1)) y ↔
        (∃ k : ℕ, y = Bω (n + 1) (k + 1)) ∨ y = Mω (n + 1) ∨
        (∃ j : Fin (n + 1), y = Pω (n + 1) (j.1 + 1))) := fun {y} hLy => by
    rcases le_or_gt y (Tω (n + 1)) with hyT | hTy
    · rw [hP.targets_le hLy hyT]
      constructor
      · rintro (hB | hM | ⟨r, hr, rfl⟩)
        · exact Or.inl hB
        · exact Or.inr (Or.inl hM)
        · exact Or.inr (Or.inr ⟨⟨r, hr⟩, rfl⟩)
      · rintro (hB | hM | ⟨j, rfl⟩)
        · exact Or.inl hB
        · exact Or.inr (Or.inl hM)
        · exact Or.inr (Or.inr ⟨j.1, j.2, rfl⟩)
    · refine iff_of_false (hL_not_rowTwo_above_T hTy) ?_
      rintro (⟨k, rfl⟩ | rfl | ⟨j, rfl⟩)
      · exact hTy.not_ge ((Bω_lt_Mω (n + 1) (k + 1)).le.trans
          ((lt_add_one _).le.trans (Mω_add_one_le_Pbase (n + 1) (n + 1))))
      · exact hTy.not_ge ((lt_add_one _).le.trans (Mω_add_one_le_Pbase (n + 1) (n + 1)))
      · exact hTy.not_ge ((Pω_strictMono (n + 1)).monotone (Nat.succ_le_of_lt j.2))
  -- (3) Global `<₁`-wall above `Tω (n + 1)` for `(Lω (n + 1), Tω (n + 1)]`
  have hno_rowOne_above_T : ∀ {u z : Ord}, Lω (n + 1) < u → u ≤ Tω (n + 1) → Tω (n + 1) < z →
      ¬ rows 1 u z := fun {u z} h1 h2 h3 => hP.no_rowOne_above h1 h2 h3
  -- (4) Global `ShiftWall` at `Tω (n + 1)`
  have hwall : ShiftWall rows (Tω (n + 1)) := by
    intro u hu
    rcases lt_trichotomy u (Lω (n + 1)) with huL | rfl | hLu
    · refine ⟨fun p q hp hq => hL_const huL ((Lω_lt_Tω (n + 1)).le.trans hp.le)
          ((Lω_lt_Tω (n + 1)).le.trans hq.le),
        fun z hz => hL_noCross huL ((Lω_lt_Tω (n + 1)).le.trans hz.le)⟩
    · refine ⟨fun p q hp hq => iff_of_true
          (hL_rowOne ((Lω_lt_Tω (n + 1)).le.trans hp.le))
          (hL_rowOne ((Lω_lt_Tω (n + 1)).le.trans hq.le)),
        fun z hz => hL_not_rowTwo_above_T hz⟩
    · refine ⟨fun p q hp hq => iff_of_false
          (hno_rowOne_above_T hLu hu hp) (hno_rowOne_above_T hLu hu hq),
        fun z hz h2 => hno_rowOne_above_T hLu hu hz (rows2_rows1 hR h2)⟩
  -- (5) No `PostP3Fork rows (n + 2)` from any `u ≤ Tω (n + 1)` reaching `Tω (n + 1) + 1`
  have hno_postP3 : ∀ {u : Ord}, u ≤ Tω (n + 1) → rows 1 u (Tω (n + 1) + 1) →
      ¬ PostP3Fork rows (n + 2) u := fun {u} hu h1 hp3 => by
    rcases lt_trichotomy u (Lω (n + 1)) with huL | rfl | hLu
    · have h1L : rows 1 u (Lω (n + 1)) :=
        rows1_between hR huL.le ((Lω_lt_Tω (n + 1)).trans (lt_add_one _)).le h1
      exact no_postP3_below_L_succ hR n ih huL h1L (hp3.mono (Nat.le_succ (n + 1)))
    · rcases hp3 with ⟨m, s, hLm, hms, h2m, h1s, g, hg_mono, hg⟩
      rcases (hL_targets_iff hLm).1 h2m with ⟨k, rfl⟩ | rfl | ⟨j, rfl⟩
      · exact hM.B_no_rowOne k hms h1s
      · have hs_le : s ≤ Mω (n + 1) + 1 :=
          le_of_not_gt fun hgt => hM.M_no_rowOne_above hgt h1s
        have hs_eq : s = Mω (n + 1) + 1 := le_antisymm hs_le (Order.add_one_le_iff.2 hms)
        have hmemP : ∀ i : Fin (n + 2), ∃ r : Fin (n + 1), g i = Pω (n + 1) (r.1 + 1) := fun i => by
          have hgi := hg i
          rw [hs_eq] at hgi
          have hL_lt_gi : Lω (n + 1) < g i := ((Lω_lt_Mω (n + 1)).trans (lt_add_one _)).trans hgi.1
          rcases (hL_targets_iff hL_lt_gi).1 hgi.2 with ⟨k, hk⟩ | hEq | ⟨r, hr⟩
          · rw [hk] at hgi
            exact absurd hgi.1 (not_lt_of_gt ((Bω_lt_Mω (n + 1) (k + 1)).trans (lt_add_one _)))
          · rw [hEq] at hgi
            exact absurd hgi.1 (not_lt_of_gt (lt_add_one _))
          · exact ⟨r, hr⟩
        let φ : Fin (n + 2) → Fin (n + 1) := fun i => Classical.choose (hmemP i)
        have hφ_spec : ∀ i, g i = Pω (n + 1) ((φ i).1 + 1) := fun i =>
          Classical.choose_spec (hmemP i)
        have hφ_inj : Function.Injective φ := fun i₁ i₂ heq => by
          apply hg_mono.injective
          rw [hφ_spec i₁, hφ_spec i₂, heq]
        have hcard := Fintype.card_le_of_injective φ hφ_inj
        simp only [Fintype.card_fin] at hcard
        omega
      · exact hP.no_rowOne_target j.1 j.2 hms h1s
    · exact hno_rowOne_above_T hLu hu (lt_add_one _) h1
  -- (6) No `<₂`-target `x ≤ Tω (n + 1)` reaches `Tω (n + 1) + 1` in row 1
  have hno_p3_reach_T : ∀ {u x : Ord}, u < x → x ≤ Tω (n + 1) → rows 2 u x →
      ¬ rows 1 x (Tω (n + 1) + 1) := fun {u x} hux hx h2 h1 => by
    rcases lt_trichotomy x (Lω (n + 1)) with hxL | rfl | hLx
    · have h1L : rows 1 x (Lω (n + 1)) :=
        rows1_between hR hxL.le ((Lω_lt_Tω (n + 1)).trans (lt_add_one _)).le h1
      exact no_p3_reach_L_succ hR n ih hux hxL h2 h1L
    · exact hL_noCross hux le_rfl h2
    · exact hno_rowOne_above_T hLx hx (lt_add_one _) h1
  -- (7) No ordinal `0 < y ≤ Tω (n + 1)` has cofinal `<₂`-predecessors
  have hno_cofinal_rowTwo : ∀ {y : Ord}, 0 < y → y ≤ Tω (n + 1) →
      ¬ (∀ a < y, ∃ x, a < x ∧ x < y ∧ rows 2 x y) := by
    intro y hy0 hyT hcof
    rcases le_or_gt y (Tω n) with hyTn | hTny
    · exact ih.no_cofinal_rowTwo hy0 hyTn hcof
    · rcases lt_trichotomy y (Lω (n + 1)) with hyL | rfl | hLy
      · have hy' : y < Tω n * ω := by rwa [← hL_eq]
        obtain ⟨k, hky, hyk⟩ := exists_block_of_lt_mul_omega hy'
        have hk0 : 0 < k := by
          by_contra hk
          have hk' : k = 0 := Nat.eq_zero_of_not_pos hk
          subst hk'
          simp only [zero_add, Nat.cast_one, mul_one] at hyk
          exact hTny.not_ge hyk.le
        rcases hky.eq_or_lt with hky_eq | hky_lt
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
          have hy_eq : Tω n * (j : Ord) + Tω n = y := by
            rw [← hky_eq, Nat.cast_succ, mul_add_one]
          have hcofT : ∀ a' < Tω n, ∃ x', a' < x' ∧ x' < Tω n ∧ rows 2 x' (Tω n) := by
            intro a' ha'
            have ha_lt : Tω n * (j : Ord) + a' < y := by
              rw [← hy_eq]; exact (add_lt_add_iff_left _).2 ha'
            obtain ⟨x, hax, hxy, h2x⟩ := hcof _ ha_lt
            have hx_gt : Tω n * (j : Ord) < x := le_self_add.trans_lt hax
            let x' := x - Tω n * (j : Ord)
            have hx_eq : Tω n * (j : Ord) + x' = x := Ordinal.add_sub_cancel_of_le hx_gt.le
            have hx'0 : 0 < x' := by
              rw [← add_lt_add_iff_left (Tω n * (j : Ord)), add_zero, hx_eq]; exact hx_gt
            have ha'x' : a' < x' := by
              rw [← add_lt_add_iff_left (Tω n * (j : Ord)), hx_eq]; exact hax
            have hx'T : x' < Tω n := by
              rw [← add_lt_add_iff_left (Tω n * (j : Ord)), hx_eq, hy_eq]; exact hxy
            exact ⟨x', ha'x', hx'T, (ih.wall.mul_nat_shift hR j hx'0 hx'T.le).2.1 (by rwa [hx_eq, hy_eq])⟩
          exact ih.no_cofinal_rowTwo (Tω_pos n) le_rfl hcofT
        · let y' := y - Tω n * (k : Ord)
          have hy_eq : Tω n * (k : Ord) + y' = y := Ordinal.add_sub_cancel_of_le hky_lt.le
          have hy'0 : 0 < y' := by
            rw [← add_lt_add_iff_left (Tω n * (k : Ord)), add_zero, hy_eq]; exact hky_lt
          have hy'T : y' < Tω n := by
            rw [← add_lt_add_iff_left (Tω n * (k : Ord)), hy_eq, ← mul_add_one, ← Nat.cast_succ]
            exact hyk
          have hcofy' : ∀ a' < y', ∃ x', a' < x' ∧ x' < y' ∧ rows 2 x' y' := by
            intro a' ha'
            have ha_lt : Tω n * (k : Ord) + a' < y := by
              rw [← hy_eq]; exact (add_lt_add_iff_left _).2 ha'
            obtain ⟨x, hax, hxy, h2x⟩ := hcof _ ha_lt
            have hx_gt : Tω n * (k : Ord) < x := le_self_add.trans_lt hax
            let x' := x - Tω n * (k : Ord)
            have hx_eq : Tω n * (k : Ord) + x' = x := Ordinal.add_sub_cancel_of_le hx_gt.le
            have hx'0 : 0 < x' := by
              rw [← add_lt_add_iff_left (Tω n * (k : Ord)), add_zero, hx_eq]; exact hx_gt
            have ha'x' : a' < x' := by
              rw [← add_lt_add_iff_left (Tω n * (k : Ord)), hx_eq]; exact hax
            have hx'y' : x' < y' := by
              rw [← add_lt_add_iff_left (Tω n * (k : Ord)), hx_eq, hy_eq]; exact hxy
            exact ⟨x', ha'x', hx'y', (ih.wall.mul_nat_shift hR k hx'0 hx'y'.le).2.1 (by rwa [hx_eq, hy_eq])⟩
          exact ih.no_cofinal_rowTwo hy'0 hy'T.le hcofy'
      · obtain ⟨x, _, hxL, h2x⟩ := hcof 0 (Lω_pos (n + 1))
        exact hL_noCross hxL le_rfl h2x
      · rcases lt_trichotomy y (Mω (n + 1)) with hyM | rfl | hMy
        · -- `Lω (n + 1) < y < Mω (n + 1)`: find `k` with `Bω (n + 1) k < y ≤ Bω (n + 1) (k + 1)`
          have hd_pos : 0 < y - Lω (n + 1) := by
            rw [← add_lt_add_iff_left (Lω (n + 1)), add_zero, Ordinal.add_sub_cancel_of_le hLy.le]
            exact hLy
          have hd_lt : y - Lω (n + 1) < coreBound * ω := by
            rw [← add_lt_add_iff_left (Lω (n + 1)), Ordinal.add_sub_cancel_of_le hLy.le]
            exact hyM
          have h_ex : ∃ m : ℕ, y - Lω (n + 1) ≤ coreBound * (m : Ord) := by
            obtain ⟨m, hm⟩ := exists_block_of_lt_mul_omega hd_lt
            exact ⟨m + 1, hm.2.le⟩
          classical
          let m := Nat.find h_ex
          have hm_le : y - Lω (n + 1) ≤ coreBound * (m : Ord) := Nat.find_spec h_ex
          have hm_pos : 0 < m := by
            by_contra hm0
            have hm' : m = 0 := Nat.eq_zero_of_not_pos hm0
            rw [hm', Nat.cast_zero, mul_zero] at hm_le
            exact hd_pos.not_ge hm_le
          obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
          have hk_lt_find : k < Nat.find h_ex := by change k < m; rw [hk_eq]; exact Nat.lt_succ_self k
          have hlo : Bω (n + 1) k < y := by
            have hlt := lt_of_not_ge (Nat.find_min h_ex hk_lt_find)
            rw [Bω, ← Ordinal.add_sub_cancel_of_le hLy.le]
            exact (add_lt_add_iff_left _).2 hlt
          have hhi : y ≤ Bω (n + 1) (k + 1) := by
            rw [hk_eq] at hm_le
            rw [Bω, ← Ordinal.add_sub_cancel_of_le hLy.le]
            exact (add_le_add_iff_left _).2 hm_le
          rcases hhi.eq_or_lt with rfl | hy_lt
          · obtain ⟨x, hLx, hxB, h2x⟩ := hcof (Lω (n + 1)) hLy
            exact hLx.ne' ((hM.B_unique k hxB).1 h2x)
          · let y' := y - Bω (n + 1) k
            have hy_eq : Bω (n + 1) k + y' = y := Ordinal.add_sub_cancel_of_le hlo.le
            have hy'0 : 0 < y' := by
              rw [← add_lt_add_iff_left (Bω (n + 1) k), add_zero, hy_eq]; exact hlo
            have hy'B : y' < coreBound := by
              rw [← add_lt_add_iff_left (Bω (n + 1) k), hy_eq, ← Bω_succ]; exact hy_lt
            have hcofy' : ∀ a' < y', ∃ x', a' < x' ∧ x' < y' ∧ rows 2 x' y' := by
              intro a' ha'
              have ha_lt : Bω (n + 1) k + a' < y := by
                rw [← hy_eq]; exact (add_lt_add_iff_left _).2 ha'
              obtain ⟨x, hax, hxy, h2x⟩ := hcof _ ha_lt
              have hx_gt : Bω (n + 1) k < x := le_self_add.trans_lt hax
              let x' := x - Bω (n + 1) k
              have hx_eq : Bω (n + 1) k + x' = x := Ordinal.add_sub_cancel_of_le hx_gt.le
              have hx'0 : 0 < x' := by
                rw [← add_lt_add_iff_left (Bω (n + 1) k), add_zero, hx_eq]; exact hx_gt
              have ha'x' : a' < x' := by
                rw [← add_lt_add_iff_left (Bω (n + 1) k), hx_eq]; exact hax
              have hx'y' : x' < y' := by
                rw [← add_lt_add_iff_left (Bω (n + 1) k), hx_eq, hy_eq]; exact hxy
              exact ⟨x', ha'x', hx'y', (hM.B_shift k hx'0 hx'y'.le hy'B).2.1 (by rwa [hx_eq, hy_eq])⟩
            exact (ih_all 0 (Nat.zero_le n)).no_cofinal_rowTwo hy'0
              (hy'B.le.trans (coreBound_le_Tω 0)) hcofy'
        · obtain ⟨x, hLx, hxM, h2x⟩ := hcof (Lω (n + 1)) (Lω_lt_Mω (n + 1))
          exact hLx.ne' ((hM.M_unique hxM).1 h2x)
        · -- `Mω (n + 1) < y ≤ Tω (n + 1)`
          rcases (Order.add_one_le_iff.2 hMy).eq_or_lt with rfl | hM1y
          · obtain ⟨x, hMx, hxM1, _⟩ := hcof (Mω (n + 1)) (lt_add_one _)
            exact (Order.add_one_le_iff.2 hMx).not_gt hxM1
          · -- `Pbase (n + 1) 0 < y ≤ Pbase (n + 1) (n + 1)`: find `r < n + 1` with `Pbase (n + 1) r < y ≤ Pω (n + 1) (r + 1)`
            have h_ex : ∃ m : ℕ, y ≤ Pbase (n + 1) m := ⟨n + 1, hyT⟩
            classical
            let m := Nat.find h_ex
            have hm_le : y ≤ Pbase (n + 1) m := Nat.find_spec h_ex
            have hm_pos : 0 < m := by
              by_contra hm0
              have hm' : m = 0 := Nat.eq_zero_of_not_pos hm0
              rw [hm', Pbase_zero] at hm_le
              exact hM1y.not_ge hm_le
            obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
            have hr_lt_n1 : r < n + 1 := Nat.lt_of_succ_le (hr_eq ▸ Nat.find_min' h_ex hyT)
            have hr_lt_find : r < Nat.find h_ex := by change r < m; rw [hr_eq]; exact Nat.lt_succ_self r
            have hlo : Pbase (n + 1) r < y := lt_of_not_ge (Nat.find_min h_ex hr_lt_find)
            have hhi : y ≤ Pω (n + 1) (r + 1) := by rw [hr_eq, Pbase_succ] at hm_le; exact hm_le
            rcases hhi.eq_or_lt with rfl | hy_lt
            · obtain ⟨x, hLx, hxP, h2x⟩ := hcof (Lω (n + 1)) hLy
              exact hLx.ne' ((hP.unique r hr_lt_n1 hxP).1 h2x)
            · let y' := y - Pbase (n + 1) r
              have hy_eq : Pbase (n + 1) r + y' = y := Ordinal.add_sub_cancel_of_le hlo.le
              have hy'0 : 0 < y' := by
                rw [← add_lt_add_iff_left (Pbase (n + 1) r), add_zero, hy_eq]; exact hlo
              have hy'B : y' < coreBound := by
                rw [← add_lt_add_iff_left (Pbase (n + 1) r), hy_eq, Pbase, ← Pω_succ]
                exact hy_lt
              have hcofy' : ∀ a' < y', ∃ x', a' < x' ∧ x' < y' ∧ rows 2 x' y' := by
                intro a' ha'
                have ha_lt : Pbase (n + 1) r + a' < y := by
                  rw [← hy_eq]; exact (add_lt_add_iff_left _).2 ha'
                obtain ⟨x, hax, hxy, h2x⟩ := hcof _ ha_lt
                have hx_gt : Pbase (n + 1) r < x := le_self_add.trans_lt hax
                let x' := x - Pbase (n + 1) r
                have hx_eq : Pbase (n + 1) r + x' = x := Ordinal.add_sub_cancel_of_le hx_gt.le
                have hx'0 : 0 < x' := by
                  rw [← add_lt_add_iff_left (Pbase (n + 1) r), add_zero, hx_eq]; exact hx_gt
                have ha'x' : a' < x' := by
                  rw [← add_lt_add_iff_left (Pbase (n + 1) r), hx_eq]; exact hax
                have hx'y' : x' < y' := by
                  rw [← add_lt_add_iff_left (Pbase (n + 1) r), hx_eq, hy_eq]; exact hxy
                exact ⟨x', ha'x', hx'y',
                  (hP.block_shift r hr_lt_n1 hx'0 hx'y'.le hy'B).2.1 (by rwa [hx_eq, hy_eq])⟩
              exact (ih_all 0 (Nat.zero_le n)).no_cofinal_rowTwo hy'0
                (hy'B.le.trans (coreBound_le_Tω 0)) hcofy'
  refine
    { wall := hwall
      L_rowOne := fun hy => hL_rowOne hy
      L_const_lt := fun hu hp hq => hL_const hu hp hq
      L_no_rowTwo_crossing := fun hu hz => hL_noCross hu hz
      B_rowTwo := hM.B_rowTwo
      B_unique := hM.B_unique
      B_no_rowOne := hM.B_no_rowOne
      B_shift := hM.B_shift
      not_rowOne_lt_M := hM.not_rowOne_lt_M
      M_rowTwo := hM.M_rowTwo
      M_unique := hM.M_unique
      M_rowOne_succ := hM.M_rowOne_succ
      M_no_rowOne_above := hM.M_no_rowOne_above
      P_rowTwo := fun j => hP.rowTwo j.1 j.2
      P_unique := fun j {u} hu => hP.unique j.1 j.2 hu
      P_no_rowOne := fun j {z} hz => hP.no_rowOne_target j.1 j.2 hz
      P_shift := fun j {a b} ha hab hb => hP.block_shift j.1 j.2 ha hab hb
      L_targets_iff := fun hLy => hL_targets_iff hLy
      no_rowOne_above_T := fun h1 h2 h3 => hno_rowOne_above_T h1 h2 h3
      no_postP3 := fun hu h1 => hno_postP3 hu h1
      no_p3_reach_T := fun hux hx h2 => hno_p3_reach_T hux hx h2
      no_cofinal_rowTwo := fun hy0 hyT => hno_cofinal_rowTwo hy0 hyT }

private theorem stage_all (hR : presents (· ≤ 2) false rows) : ∀ n : ℕ, Stage rows n := fun n =>
  Nat.strongRecOn n fun k ih => by
    cases k with
    | zero => exact stage_zero hR
    | succ m => exact stage_succ hR m (fun j hj => ih j (Nat.lt_succ_of_le hj))

/-! ### 3. Public Pure-`R₂` Theorems and Pure-`R₃` Transfer (Lineages II-7) -/

/-- **Full `<₁`-reach from `Lω n = coreBound * ω ^ (ω + n)`:** for all `y ≥ Lω n`,
`rows 1 (Lω n) y`. -/
theorem Lω_rowOne_all (hR : presents (· ≤ 2) false rows) (n : ℕ) {y : Ord} (hy : Lω n ≤ y) :
    rows 1 (Lω n) y :=
  (stage_all hR n).L_rowOne hy

/-- **Pre-limit `ω`-fork at `Lω n`:** `rows 2 (Lω n) (Bω n (k + 1))` for all `n, k : ℕ`. -/
theorem Lω_rowTwo_Bω (hR : presents (· ≤ 2) false rows) (n k : ℕ) :
    rows 2 (Lω n) (Bω n (k + 1)) :=
  (stage_all hR n).B_rowTwo k

/-- **Unique `<₂`-predecessor of `Bω n (k + 1)`:** every proper `<₂`-predecessor is `Lω n`. -/
theorem Bω_succ_unique_pred (hR : presents (· ≤ 2) false rows) (n k : ℕ) {u : Ord}
    (hu : u < Bω n (k + 1)) : rows 2 u (Bω n (k + 1)) ↔ u = Lω n :=
  (stage_all hR n).B_unique k hu

/-- **`<₁`-isolation of `Bω n (k + 1)`:** `Bω n (k + 1)` has no proper `<₁`-successor. -/
theorem Bω_succ_not_rowOne (hR : presents (· ≤ 2) false rows) (n k : ℕ) {z : Ord}
    (hz : Bω n (k + 1) < z) : ¬ rows 1 (Bω n (k + 1)) z :=
  (stage_all hR n).B_no_rowOne k hz

/-- **Open block shift in the pre-limit `ω`-fork:** `(Bω n k, Bω n (k + 1))` shifts to `(0, coreBound)`. -/
theorem Bω_block_shift (hR : presents (· ≤ 2) false rows) (n k : ℕ) {a b : Ord}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < coreBound) :
    (rows 1 (Bω n k + a) (Bω n k + b) ↔ rows 1 a b) ∧
    (rows 2 (Bω n k + a) (Bω n k + b) ↔ rows 2 a b) :=
  (stage_all hR n).B_shift k ha hab hb

/-- **Limit `<₂`-target at `Lω n`:** `rows 2 (Lω n) (Mω n)`. -/
theorem Lω_rowTwo_Mω (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    rows 2 (Lω n) (Mω n) :=
  (stage_all hR n).M_rowTwo

/-- **Unique `<₂`-predecessor of `Mω n`:** every proper `<₂`-predecessor is `Lω n`. -/
theorem Mω_unique_pred (hR : presents (· ≤ 2) false rows) (n : ℕ) {u : Ord}
    (hu : u < Mω n) : rows 2 u (Mω n) ↔ u = Lω n :=
  (stage_all hR n).M_unique hu

/-- **Sharp `P₃` at `Mω n`:** `rows 1 (Mω n) (Mω n + 1)` and `∀ z > Mω n + 1, ¬ rows 1 (Mω n) z`. -/
theorem Mω_rowOne_succ (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    rows 1 (Mω n) (Mω n + 1) :=
  (stage_all hR n).M_rowOne_succ

theorem Mω_not_rowOne_above_succ (hR : presents (· ≤ 2) false rows) (n : ℕ) {z : Ord}
    (hz : Mω n + 1 < z) : ¬ rows 1 (Mω n) z :=
  (stage_all hR n).M_no_rowOne_above hz

/-- **Post-`P₃` `<₂`-reentry targets at `Lω n`:** for each `j : Fin n`,
`rows 2 (Lω n) (Pω n (j.1 + 1))`. At `n = 1`, this is the first beyond-core post-`P₃`
`<₂`-reentry: `Lω 1 <₂ Mω 1 <₁ Mω 1 + 1 < Pω 1 1` with `Lω 1 <₂ Pω 1 1`. -/
theorem Lω_rowTwo_Pω (hR : presents (· ≤ 2) false rows) (n : ℕ) (j : Fin n) :
    rows 2 (Lω n) (Pω n (j.1 + 1)) :=
  (stage_all hR n).P_rowTwo j

/-- **Unique `<₂`-predecessor of `Pω n (j.1 + 1)`:** every proper `<₂`-predecessor is `Lω n`. -/
theorem Pω_succ_unique_pred (hR : presents (· ≤ 2) false rows) (n : ℕ) (j : Fin n) {u : Ord}
    (hu : u < Pω n (j.1 + 1)) : rows 2 u (Pω n (j.1 + 1)) ↔ u = Lω n :=
  (stage_all hR n).P_unique j hu

/-- **`<₁`-isolation of `Pω n (j.1 + 1)`:** `Pω n (j.1 + 1)` has no proper `<₁`-successor. -/
theorem Pω_succ_not_rowOne (hR : presents (· ≤ 2) false rows) (n : ℕ) (j : Fin n) {z : Ord}
    (hz : Pω n (j.1 + 1) < z) : ¬ rows 1 (Pω n (j.1 + 1)) z :=
  (stage_all hR n).P_no_rowOne j hz

/-- **Open block shift in the post-`P₃` interval:** `(Pbase n j, Pω n (j + 1))` shifts to `(0, coreBound)`. -/
theorem Pω_block_shift (hR : presents (· ≤ 2) false rows) (n : ℕ) (j : Fin n) {a b : Ord}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < coreBound) :
    (rows 1 (Pbase n j.1 + a) (Pbase n j.1 + b) ↔ rows 1 a b) ∧
    (rows 2 (Pbase n j.1 + a) (Pbase n j.1 + b) ↔ rows 2 a b) :=
  (stage_all hR n).P_shift j ha hab hb

/-- **Complete global `<₂`-target classification for `Lω n` across all of `Ord`:**
the proper `<₂`-targets of `Lω n = coreBound * ω ^ (ω + n)` are precisely:
- the `ω`-fork `Bω n (k + 1)` (`k : ℕ`),
- the limit target `Mω n` (carrying a sharp `P₃` to `Mω n + 1`), and
- the `n` post-`P₃` reentry targets `Pω n (j + 1)` (`j : Fin n`). -/
theorem Lω_rowTwo_targets_iff (hR : presents (· ≤ 2) false rows) (n : ℕ) {y : Ord} (hy : Lω n < y) :
    rows 2 (Lω n) y ↔
      (∃ k : ℕ, y = Bω n (k + 1)) ∨ y = Mω n ∨ (∃ j : Fin n, y = Pω n (j.1 + 1)) :=
  (stage_all hR n).L_targets_iff hy

/-- **Global `ShiftWall` at `Tω n`:** for every `n : ℕ`, `Tω n = Pω n n` is a `ShiftWall`. -/
theorem Tω_shiftWall (hR : presents (· ≤ 2) false rows) (n : ℕ) : ShiftWall rows (Tω n) :=
  (stage_all hR n).wall

/-- **First beyond-core post-`P₃` `<₂`-reentry (at `n = 1`):**
`Lω 1 <₂ Mω 1 <₁ Mω 1 + 1 < Pω 1 1` and `Lω 1 <₂ Pω 1 1`. -/
theorem first_beyond_core_post_P3_reentry (hR : presents (· ≤ 2) false rows) :
    rows 2 (Lω 1) (Mω 1) ∧ rows 1 (Mω 1) (Mω 1 + 1) ∧
    Mω 1 + 1 < Pω 1 1 ∧ rows 2 (Lω 1) (Pω 1 1) :=
  ⟨Lω_rowTwo_Mω hR 1, Mω_rowOne_succ hR 1,
   Pω_strictMono 1 (Nat.zero_lt_one), Lω_rowTwo_Pω hR 1 ⟨0, Nat.zero_lt_one⟩⟩

/-- **Cofinal `<₂`-predecessor lower bound up to `coreBound * ω ^ (ω * 2)`:**
no ordinal `0 < y < coreBound * ω ^ (ω * 2)` has cofinal `<₂`-predecessors in `S2`. -/
theorem coreBound_mul_omega_pow_omega_mul_two_le_of_cofinal_rowTwo {y : Ord} (hy0 : 0 < y)
    (hcof : ∀ a < y, ∃ x, a < x ∧ x < y ∧ S2 2 x y) :
    coreBound * ω ^ (ω * 2) ≤ y := by
  by_contra hlt
  obtain ⟨n, hn⟩ := exists_Lω_gt_of_lt_omega_mul_two (lt_of_not_ge hlt)
  exact (stage_all S2_presents n).no_cofinal_rowTwo hy0 (hn.le.trans (Lω_lt_Tω n).le) hcof

/-- **Pure-`R₃` `<₃`-source bound past `coreBound * ω ^ (ω * 2)` (Lineages II-7):**
in every pure-`R₃` presentation `R`, every proper `<₃`-source `a` satisfies
`coreBound * ω ^ (ω * 2) < a`. -/
theorem coreBound_mul_omega_pow_omega_mul_two_lt_third_source {R : Rows}
    (hR : presents (· ≤ 3) false R) {a c : Ord} (hac : a < c) (h : R 3 a c) :
    coreBound * ω ^ (ω * 2) < a := by
  have hge : Order.succ (coreBound * ω ^ (ω * 2)) ≤ a := by
    apply third_source_ge_of_pureR2 hR _ hac h
    intro b hblim hb
    obtain ⟨y, hy0, hyb, hycof⟩ := hb 0 hblim.bot_lt
    have hlt : coreBound * ω ^ (ω * 2) < b :=
      (coreBound_mul_omega_pow_omega_mul_two_le_of_cofinal_rowTwo hy0 hycof).trans_lt hyb
    exact Order.succ_le_of_lt hlt
  exact Order.lt_succ (coreBound * ω ^ (ω * 2)) |>.trans_le hge

/-- No `<₃`-target lies at or below `Order.succ (coreBound * ω ^ (ω * 2))`. -/
theorem rowTargets3_above_coreBound_mul_omega_pow_omega_mul_two {R : Rows}
    (hR : presents (· ≤ 3) false R) :
    RowTargetsAbove R 3 (Order.succ (coreBound * ω ^ (ω * 2))) := fun _ _ hac h =>
  Order.succ_le_of_lt ((coreBound_mul_omega_pow_omega_mul_two_lt_third_source hR hac h).trans hac)

/-- **Pure-`R₃` / pure-`R₂` agreement through `Order.succ (coreBound * ω ^ (ω * 2))` (II-7).** -/
theorem agreement_through_coreBound_mul_omega_pow_omega_mul_two {R : Rows}
    (hR : presents (· ≤ 3) false R) :
    ∀ b, b ≤ Order.succ (coreBound * ω ^ (ω * 2)) → ∀ k, k ≤ 2 → ∀ a, (R k a b ↔ S2 k a b) :=
  lower_two_agreement_of_rowTargets hR (rowTargets3_above_coreBound_mul_omega_pow_omega_mul_two hR)

/-- **All post-`P₃` `<₂`-reentries transfer into every pure-`R₃` presentation (II-7):**
for every `n : ℕ` and every `j : Fin n`,
`R 2 (Lω n) (Mω n) ∧ R 1 (Mω n) (Mω n + 1) ∧ R 2 (Lω n) (Pω n (j.1 + 1))`,
and `Mω n` has sharp `<₁`-reach (`∀ z > Mω n + 1, ¬ R 1 (Mω n) z`). -/
theorem post_P3_reentry_in_R3 {R : Rows} (hR : presents (· ≤ 3) false R) (n : ℕ) (j : Fin n) :
    R 2 (Lω n) (Mω n) ∧ R 1 (Mω n) (Mω n + 1) ∧ R 2 (Lω n) (Pω n (j.1 + 1)) := by
  have hT_lt : Tω n < coreBound * ω ^ (ω * 2) := by
    have hL : Lω (n + 1) < coreBound * ω ^ (ω * 2) := by
      rw [Lω]
      apply mul_lt_mul_of_pos_left _ coreBound_pos
      apply (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2
      rw [show ω * (2 : Ord) = ω + ω by rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]]
      exact (add_lt_add_iff_left ω).2 (Ordinal.natCast_lt_omega0 (n + 1))
    have hTL : Tω n < Lω (n + 1) := by
      rw [← Tω_mul_omega_eq_Lω_succ n]
      simpa [mul_one] using mul_nat_lt_mul_omega (Tω_pos n) 1
    exact hTL.trans hL
  have hT_le : Tω n ≤ Order.succ (coreBound * ω ^ (ω * 2)) :=
    (hT_lt.trans (Order.lt_succ _)).le
  have hM_le : Mω n ≤ Order.succ (coreBound * ω ^ (ω * 2)) :=
    ((lt_add_one _).le.trans (Mω_add_one_le_Pbase n n)).trans hT_le
  have hM1_le : Mω n + 1 ≤ Order.succ (coreBound * ω ^ (ω * 2)) :=
    (Mω_add_one_le_Pbase n n).trans hT_le
  have hP_le : Pω n (j.1 + 1) ≤ Order.succ (coreBound * ω ^ (ω * 2)) :=
    ((Pω_strictMono n).monotone (Nat.succ_le_of_lt j.2)).trans hT_le
  refine ⟨(agreement_through_coreBound_mul_omega_pow_omega_mul_two hR _ hM_le 2 le_rfl _).2
      (Lω_rowTwo_Mω S2_presents n),
    (agreement_through_coreBound_mul_omega_pow_omega_mul_two hR _ hM1_le 1 (by decide) _).2
      (Mω_rowOne_succ S2_presents n),
    (agreement_through_coreBound_mul_omega_pow_omega_mul_two hR _ hP_le 2 le_rfl _).2
      (Lω_rowTwo_Pω S2_presents n j)⟩

theorem Mω_not_rowOne_above_succ_in_R3 {R : Rows} (hR : presents (· ≤ 3) false R) (n : ℕ)
    {z : Ord} (hz : Mω n + 1 < z) : ¬ R 1 (Mω n) z := by
  intro h1
  have hM2_le : Mω n + 2 ≤ Order.succ (coreBound * ω ^ (ω * 2)) := by
    have hM1_lt : Mω n + 1 < coreBound * ω ^ (ω * 2) := by
      have hL : Lω (n + 1) < coreBound * ω ^ (ω * 2) := by
        rw [Lω]
        apply mul_lt_mul_of_pos_left _ coreBound_pos
        apply (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2
        rw [show ω * (2 : Ord) = ω + ω by rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]]
        exact (add_lt_add_iff_left ω).2 (Ordinal.natCast_lt_omega0 (n + 1))
      have hTL : Tω n < Lω (n + 1) := by
        rw [← Tω_mul_omega_eq_Lω_succ n]
        simpa [mul_one] using mul_nat_lt_mul_omega (Tω_pos n) 1
      exact (Mω_add_one_le_Pbase n n).trans_lt (hTL.trans hL)
    rw [show Mω n + 2 = Order.succ (Mω n + 1) by rw [Order.succ_eq_add_one, add_assoc]; norm_num]
    exact Order.succ_le_succ hM1_lt.le
  have h2z : Mω n + 2 ≤ z := by
    rw [show Mω n + 2 = Order.succ (Mω n + 1) by rw [Order.succ_eq_add_one, add_assoc]; norm_num]
    exact Order.succ_le_of_lt hz
  have h1_two : R 1 (Mω n) (Mω n + 2) := rowOne_between hR (by decide) le_self_add h2z h1
  have hS2 : S2 1 (Mω n) (Mω n + 2) :=
    (agreement_through_coreBound_mul_omega_pow_omega_mul_two hR _ hM2_le 1 (by decide) _).1 h1_two
  exact Mω_not_rowOne_above_succ S2_presents n ((add_lt_add_iff_left (Mω n)).2 (by norm_num)) hS2

end LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo

#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.Lω_rowOne_all
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.Lω_rowTwo_Bω
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.Bω_succ_unique_pred
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.Bω_succ_not_rowOne
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.Bω_block_shift
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.Lω_rowTwo_Mω
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.Mω_unique_pred
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.Mω_rowOne_succ
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.Mω_not_rowOne_above_succ
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.Lω_rowTwo_Pω
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.Pω_succ_unique_pred
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.Pω_succ_not_rowOne
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.Pω_block_shift
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.Lω_rowTwo_targets_iff
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.Tω_shiftWall
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.first_beyond_core_post_P3_reentry
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.coreBound_mul_omega_pow_omega_mul_two_le_of_cofinal_rowTwo
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.coreBound_mul_omega_pow_omega_mul_two_lt_third_source
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.rowTargets3_above_coreBound_mul_omega_pow_omega_mul_two
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.agreement_through_coreBound_mul_omega_pow_omega_mul_two
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.post_P3_reentry_in_R3
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo.Mω_not_rowOne_above_succ_in_R3
