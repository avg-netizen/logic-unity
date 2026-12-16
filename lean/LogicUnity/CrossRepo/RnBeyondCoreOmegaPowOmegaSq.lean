import LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo
import R1Calculator

/-!
# RnBeyondCoreOmegaPowOmegaSq: Beyond-Core Iterated `P₃` Chains at `coreBound · ω^(ω·(k+1)+n)`, Global `ShiftWall` Induction, and Pure-`R₃` Transfer Through `coreBound · ω^(ω²)` (II-7)

Continuing A-R1108 (`RnBeyondCoreOmegaMulTwo`, Component 3 & Lineages II-7), this file establishes
unconditionally in pure `R₂` (`presents (· ≤ 2) false rows`) the complete `<₁`/`<₂` structure of
all levels `L2 k n := coreBound * ω ^ (ω * (k + 1) + n)` (`k, n : ℕ`) and transfers the resulting
bounds and configurations to every pure `R₃` presentation (`presents (· ≤ 3) false R`):

1. **Universal `WallLimit` engine (`WallLimit rows L`):**
   Unifies the successor limit `L = X * ω` and the `ω`-block supremum `L = ⨆ n, T2 k n` under a
   single cofinal-`ShiftWall` hypothesis, supplying `rowOne_all`, `const_lt`, `no_rowTwo_crossing`,
   `noShort_above`, `rowTwo_of_prefix_iso`, and `close_omega_block`.
2. **Inductive stage `Stage2 rows k n` for all `k, n : ℕ`:**
   - `L2 k n := coreBound * ω ^ (ω * (k + 1) + n)` has full `<₁`-reach (`∀ y ≥ L2 k n, rows 1 (L2 k n) y`).
   - `k + 1` iterated `ω`-forks `B2 k n i m := L2 k n + coreBound * (ω * i + (m + 1))`
     (`i : Fin (k + 1)`, `m : ℕ`) and `k + 1` limit `<₂`-targets
     `M2 k n i := L2 k n + coreBound * (ω * (i + 1))`, each with sharp `P₃`
     (`rows 1 (M2 k n i) (M2 k n i + 1)` and `∀ z > M2 k n i + 1, ¬ rows 1 (M2 k n i) z`).
   - `n` post-`M2 k n k` `<₂`-targets `P2 k n (j + 1) := L2 k n + coreBound * (ω * (k + 1) + (j + 1))`
     (`j : Fin n`), each `<₁`-isolated with unique proper `<₂`-predecessor `L2 k n`.
   - `L2_rowTwo_targets_iff`: global classification of all proper `<₂`-targets of `L2 k n` in `Ord`.
   - `T2_shiftWall`: global `ShiftWall` at `T2 k n := P2 k n n`, with
     `T2 k n * ω = L2 k (n + 1)` and `⨆ n, T2 k n = L2 (k + 1) 0`.
3. **Supremum `coreBound * ω ^ (ω ^ 2)` and Pure-`R₃` transfer (II-7):**
   - `coreBound_mul_omega_pow_omega_sq_le_of_cofinal_rowTwo`
   - `coreBound_mul_omega_pow_omega_sq_lt_third_source`
   - `rowTargets3_above_coreBound_mul_omega_pow_omega_sq`
   - `agreement_through_coreBound_mul_omega_pow_omega_sq`
   - `iterated_P3Chain_in_R3`
-/

namespace LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq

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
open LogicUnity.CrossRepo.RnBeyondCoreOmegaFork (Lw B Mw Lw_pos L_block_shift)
open LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo (Lω Bω Mω Pω Tω Pbase
  coreBound_isSuccLimit omega0_le_coreBound one_add_coreBound
  Lω_zero Bω_zero_n Mω_zero Tω_zero Bω_zero Bω_succ Bω_strictMono Lω_le_Bω Bω_lt_Mω
  Lω_lt_Mω Pω_zero Pω_succ Pω_strictMono Mω_lt_Pω Lω_lt_Tω Lω_pos Tω_pos
  Lω_mul_omega Tω_mul_omega_eq_Lω_succ Tω_lt_Lω_succ Lω_strictMono Tω_strictMono
  Lω_lt_mul_omega_pow_omega_mul_two Tω_lt_mul_omega_pow_omega_mul_two
  exists_Lω_gt_of_lt_omega_mul_two coreBound_le_Tω
  Lω_rowOne_all Lω_rowTwo_Bω Bω_succ_unique_pred Bω_succ_not_rowOne Bω_block_shift
  Lω_rowTwo_Mω Mω_unique_pred Mω_rowOne_succ Mω_not_rowOne_above_succ
  Lω_rowTwo_Pω Pω_succ_unique_pred Pω_succ_not_rowOne Pω_block_shift
  Lω_rowTwo_targets_iff Tω_shiftWall)
open scoped Ordinal

variable {rows : Rows}

/-! ### 0. Definitions and ordinal arithmetic -/

/-- Level `(k, n)`: `L2 k n := coreBound * ω ^ (ω * (k + 1) + n)`.
For `k = 0`, `L2 0 n = Lω n = coreBound * ω ^ (ω + n)`. -/
noncomputable def L2 (k n : ℕ) : Ord :=
  coreBound * ω ^ (ω * ((k + 1 : ℕ) : Ord) + (n : Ord))

/-- The `i`-th limit `<₂`-target at level `(k, n)`:
`M2 k n i := L2 k n + coreBound * (ω * (i + 1))`. -/
noncomputable def M2 (k n i : ℕ) : Ord :=
  L2 k n + coreBound * (ω * ((i + 1 : ℕ) : Ord))

/-- The `m`-th pre-limit fork target in the `i`-th `ω`-block at level `(k, n)`:
`B2 k n i m := L2 k n + coreBound * (ω * i + (m + 1))`. -/
noncomputable def B2 (k n i m : ℕ) : Ord :=
  L2 k n + coreBound * (ω * (i : Ord) + ((m + 1 : ℕ) : Ord))

/-- The base of the `m`-th `(0, coreBound)` block in the `i`-th `ω`-block at level `(k, n)`:
- `i = 0, m = 0`: `L2 k n`
- `i = r + 1, m = 0`: `M2 k n r + 1`
- `m = m' + 1`: `B2 k n i m'` -/
noncomputable def Bbase2 (k n : ℕ) : ℕ → ℕ → Ord
  | 0, 0 => L2 k n
  | i + 1, 0 => M2 k n i + 1
  | i, m + 1 => B2 k n i m

/-- Post-`M2 k n k` boundaries at level `(k, n)`:
`P2 k n 0 = M2 k n k + 1`, `P2 k n (j + 1) = L2 k n + coreBound * (ω * (k + 1) + (j + 1))`. -/
noncomputable def P2 (k n : ℕ) : ℕ → Ord
  | 0 => M2 k n k + 1
  | j + 1 => L2 k n + coreBound * (ω * ((k + 1 : ℕ) : Ord) + ((j + 1 : ℕ) : Ord))

/-- The global `ShiftWall` at level `(k, n)`: `T2 k n := P2 k n n`. -/
noncomputable def T2 (k n : ℕ) : Ord := P2 k n n

theorem L2_zero (n : ℕ) : L2 0 n = Lω n := by simp [L2, Lω]

theorem M2_zero (n : ℕ) : M2 0 n 0 = Mω n := by simp [M2, Mω, L2_zero]

theorem B2_zero (n m : ℕ) : B2 0 n 0 m = Bω n (m + 1) := by simp [B2, Bω, L2_zero]

theorem Bbase2_zero (n m : ℕ) : Bbase2 0 n 0 m = Bω n m := by
  cases m with
  | zero => simp [Bbase2, Bω, L2_zero]
  | succ m => simp [Bbase2, B2_zero]

theorem P2_zero_eq (n j : ℕ) : P2 0 n j = Pω n j := by
  cases j with
  | zero => simp [P2, Pω, M2_zero]
  | succ j => simp [P2, Pω, L2_zero]

theorem T2_zero_eq (n : ℕ) : T2 0 n = Tω n := P2_zero_eq n n

theorem Bbase2_add_coreBound (k n i m : ℕ) : Bbase2 k n i m + coreBound = B2 k n i m := by
  cases m with
  | zero =>
    cases i with
    | zero => simp [Bbase2, B2]
    | succ r =>
      simp only [Bbase2, M2, B2, add_assoc, one_add_coreBound]
      rw [← mul_add_one, Nat.cast_one]
  | succ m =>
    simp only [Bbase2, B2, add_assoc]
    rw [← mul_add_one, add_assoc, ← Nat.cast_succ]
    rfl

theorem P2_succ (k n j : ℕ) : P2 k n (j + 1) = P2 k n j + coreBound := by
  cases j with
  | zero =>
    simp only [P2, M2, add_assoc, one_add_coreBound]
    rw [← mul_add_one, Nat.cast_one]
  | succ j =>
    simp only [P2, add_assoc]
    rw [← mul_add_one, add_assoc, ← Nat.cast_succ]
    rfl

theorem P2_strictMono (k n : ℕ) : StrictMono (P2 k n) :=
  strictMono_nat_of_lt_succ fun j => by rw [P2_succ]; exact lt_add_of_pos_right _ coreBound_pos

theorem B2_strictMono_m (k n i : ℕ) : StrictMono (B2 k n i) := fun _ _ h =>
  (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_left
    ((add_lt_add_iff_left _).2 (Nat.cast_lt.2 (Nat.succ_lt_succ h))) coreBound_pos)

theorem B2_lt_M2 (k n i m : ℕ) : B2 k n i m < M2 k n i := by
  simp only [B2, M2]
  apply (add_lt_add_iff_left _).2
  apply mul_lt_mul_of_pos_left _ coreBound_pos
  have h1 : (ω : Ord) * ((i + 1 : ℕ) : Ord) = ω * (i : Ord) + ω := by
    rw [Nat.cast_succ, mul_add_one]
  rw [h1]
  exact (add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 (m + 1))

theorem M2_lt_Bbase2_succ (k n i m : ℕ) : M2 k n i < Bbase2 k n (i + 1) m := by
  cases m with
  | zero => simp [Bbase2]
  | succ m =>
    simp only [Bbase2, M2, B2]
    have hpos : (0 : Ord) < ((m + 1 : ℕ) : Ord) := by
      rw [← Nat.cast_zero]; exact Nat.cast_lt.2 (Nat.succ_pos m)
    exact (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hpos) coreBound_pos)

theorem M2_strictMono (k n : ℕ) : StrictMono (M2 k n) := fun _ _ h =>
  (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (Nat.cast_lt.2 (Nat.succ_lt_succ h)) omega0_pos) coreBound_pos)

theorem L2_lt_B2 (k n i m : ℕ) : L2 k n < B2 k n i m := by
  have hpos : (0 : Ord) < ((m + 1 : ℕ) : Ord) := by
    rw [← Nat.cast_zero]; exact Nat.cast_lt.2 (Nat.succ_pos m)
  exact lt_add_of_pos_right _ (mul_pos coreBound_pos (lt_of_lt_of_le hpos le_add_self))

theorem L2_le_Bbase2 (k n i m : ℕ) : L2 k n ≤ Bbase2 k n i m := by
  cases m with
  | zero =>
    cases i with
    | zero => exact le_rfl
    | succ r => exact le_self_add.trans (lt_add_one _).le
  | succ m =>
    cases i <;> exact (L2_lt_B2 k n _ m).le

theorem L2_lt_M2 (k n i : ℕ) : L2 k n < M2 k n i := (L2_lt_B2 k n i 0).trans (B2_lt_M2 k n i 0)

theorem M2_lt_P2 (k n j : ℕ) : M2 k n k < P2 k n j :=
  (lt_add_one _).trans_le ((P2_strictMono k n).monotone (Nat.zero_le j))

theorem L2_lt_T2 (k n : ℕ) : L2 k n < T2 k n := (L2_lt_M2 k n k).trans (M2_lt_P2 k n n)

theorem L2_pos (k n : ℕ) : (0 : Ord) < L2 k n :=
  mul_pos coreBound_pos (Ordinal.opow_pos _ omega0_pos)

theorem T2_pos (k n : ℕ) : (0 : Ord) < T2 k n := (L2_pos k n).trans (L2_lt_T2 k n)

theorem coreBound_le_L2 (k n : ℕ) : coreBound ≤ L2 k n :=
  Ordinal.le_mul_left coreBound (Ordinal.opow_pos _ omega0_pos)

theorem coreBound_le_T2 (k n : ℕ) : coreBound ≤ T2 k n :=
  (coreBound_le_L2 k n).trans (L2_lt_T2 k n).le

theorem L2_mul_omega (k n : ℕ) : L2 k n * ω = L2 k (n + 1) := by
  simp only [L2, mul_assoc, ← Ordinal.opow_succ, Order.succ_eq_add_one, add_assoc, Nat.cast_succ]

theorem T2_lt_L2_mul_two (k n : ℕ) : T2 k n < L2 k n * 2 := by
  have h1 : (ω : Ord) * ((k + 1 : ℕ) : Ord) + (n : Ord) + 1 <
      ω ^ (ω * ((k + 1 : ℕ) : Ord) + (n : Ord)) := by
    have hlt : (ω : Ord) * ((k + 1 : ℕ) : Ord) + (n : Ord) + 1 < ω ^ (2 : Ord) := by
      have hω2 : (ω : Ord) ^ (2 : Ord) = ω * ω := by
        rw [show (2 : Ord) = 1 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
      rw [hω2]
      have h1 : (ω : Ord) * ((k + 1 : ℕ) : Ord) + (n : Ord) + 1 < ω * ((k + 2 : ℕ) : Ord) := by
        have hstep : (ω : Ord) * ((k + 2 : ℕ) : Ord) = ω * ((k + 1 : ℕ) : Ord) + ω := by
          rw [show (k + 2 : ℕ) = (k + 1) + 1 by omega, Nat.cast_succ, mul_add_one]
        rw [hstep, add_assoc]
        exact (add_lt_add_iff_left _).2 (by
          rw [← Nat.cast_succ]; exact Ordinal.natCast_lt_omega0 (n + 1))
      exact h1.trans (mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 (k + 2)) omega0_pos)
    have h2le : (2 : Ord) ≤ ω * ((k + 1 : ℕ) : Ord) + (n : Ord) := by
      calc (2 : Ord) ≤ ω := (Ordinal.natCast_lt_omega0 2).le
        _ = ω * (1 : Ord) := (mul_one _).symm
        _ ≤ ω * ((k + 1 : ℕ) : Ord) :=
            mul_le_mul_right (Nat.one_le_cast.2 (Nat.succ_pos k)) ω
        _ ≤ _ := le_self_add
    exact hlt.trans_le (Ordinal.opow_le_opow_right omega0_pos h2le)
  have h2 : T2 k n ≤ L2 k n + coreBound * (ω * ((k + 1 : ℕ) : Ord) + (n : Ord) + 1) := by
    cases n with
    | zero =>
      simp only [T2, P2, M2, Nat.cast_zero, add_zero, add_assoc]
      apply (add_le_add_iff_left _).2
      rw [mul_add_one]
      exact (add_le_add_iff_left _).2 (Order.one_le_iff_pos.2 coreBound_pos)
    | succ n =>
      simp only [T2, P2]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right le_self_add coreBound)
  calc T2 k n ≤ L2 k n + coreBound * (ω * ((k + 1 : ℕ) : Ord) + (n : Ord) + 1) := h2
    _ < L2 k n + coreBound * ω ^ (ω * ((k + 1 : ℕ) : Ord) + (n : Ord)) :=
        (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_left h1 coreBound_pos)
    _ = L2 k n * 2 := by
        change L2 k n + L2 k n = L2 k n * 2
        rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]

theorem T2_mul_omega_eq_L2_succ (k n : ℕ) : T2 k n * ω = L2 k (n + 1) := by
  apply le_antisymm
  · rw [← L2_mul_omega k n]
    have hmul : T2 k n * ω = ⨆ m : ℕ, T2 k n * (m : Ord) := by simp
    rw [hmul]
    refine Ordinal.iSup_le fun m => ?_
    have hm1 : T2 k n * (m : Ord) ≤ (L2 k n * 2) * (m : Ord) :=
      mul_le_mul_left (T2_lt_L2_mul_two k n).le _
    calc T2 k n * (m : Ord) ≤ (L2 k n * 2) * (m : Ord) := hm1
      _ = L2 k n * ((2 * m : ℕ) : Ord) := by rw [mul_assoc]; simp
      _ ≤ L2 k n * ω := mul_le_mul_right (Ordinal.natCast_lt_omega0 (2 * m)).le _
  · rw [← L2_mul_omega k n]
    exact mul_le_mul_left (L2_lt_T2 k n).le ω

theorem T2_lt_L2_succ (k n : ℕ) : T2 k n < L2 k (n + 1) := by
  rw [← T2_mul_omega_eq_L2_succ k n]
  exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 1) (T2_pos k n) |> fun h => by
    rwa [Nat.cast_one, mul_one] at h

theorem L2_strictMono_n (k : ℕ) : StrictMono (L2 k) :=
  strictMono_nat_of_lt_succ fun n => (L2_lt_T2 k n).trans (T2_lt_L2_succ k n)

theorem T2_strictMono_n (k : ℕ) : StrictMono (T2 k) :=
  strictMono_nat_of_lt_succ fun n => (T2_lt_L2_succ k n).trans (L2_lt_T2 k (n + 1))

theorem L2_lt_next_k (k n : ℕ) : L2 k n < L2 (k + 1) 0 := by
  simp only [L2, Nat.cast_zero, add_zero]
  apply mul_lt_mul_of_pos_left _ coreBound_pos
  rw [Ordinal.opow_lt_opow_iff_right one_lt_omega0]
  have hstep : (ω : Ord) * ((k + 2 : ℕ) : Ord) = ω * ((k + 1 : ℕ) : Ord) + ω := by
    rw [show (k + 2 : ℕ) = (k + 1) + 1 by omega, Nat.cast_succ, mul_add_one]
  change ω * ((k + 1 : ℕ) : Ord) + (n : Ord) < ω * ((k + 2 : ℕ) : Ord)
  rw [hstep]
  exact (add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 n)

theorem T2_lt_next_k (k n : ℕ) : T2 k n < L2 (k + 1) 0 :=
  (T2_lt_L2_succ k n).trans (L2_lt_next_k k (n + 1))

theorem exists_T2_gt_of_lt_next_k (k : ℕ) {x : Ord} (hx : x < L2 (k + 1) 0) :
    ∃ n : ℕ, x < T2 k n := by
  have hsup : L2 (k + 1) 0 = ⨆ n : ℕ, L2 k n := by
    apply le_antisymm
    · have hstep : L2 (k + 1) 0 = coreBound * ω ^ (ω * ((k + 1 : ℕ) : Ord)) * ω ^ (ω : Ord) := by
        simp only [L2, Nat.cast_zero, add_zero]
        rw [show (k + 1 + 1 : ℕ) = (k + 1) + 1 by omega, Nat.cast_succ, mul_add_one,
          Ordinal.opow_add, mul_assoc]
      rw [hstep]
      have hω : (ω : Ord) ^ (ω : Ord) = ⨆ n : ℕ, (ω : Ord) ^ (n : Ord) := by
        have h1 : (ω : Ord) = ⨆ n : ℕ, (n : Ord) := by simp
        conv_lhs => arg 2; rw [h1]
        rw [(Ordinal.isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
      rw [hω, (Ordinal.isNormal_mul_right
        (mul_pos coreBound_pos (Ordinal.opow_pos _ omega0_pos))).map_iSup
        (Ordinal.bddAbove_of_small)]
      refine Ordinal.iSup_le fun n => ?_
      rw [mul_assoc, ← Ordinal.opow_add]
      exact Ordinal.le_iSup (fun m => L2 k m) n
    · exact Ordinal.iSup_le fun n => (L2_lt_next_k k n).le
  rw [hsup, Ordinal.lt_iSup_iff] at hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, hn.trans (L2_lt_T2 k n)⟩

theorem L2_lt_omega_pow_omega_sq (k n : ℕ) : L2 k n < coreBound * ω ^ (ω ^ (2 : Ord)) := by
  simp only [L2]
  apply mul_lt_mul_of_pos_left _ coreBound_pos
  rw [Ordinal.opow_lt_opow_iff_right one_lt_omega0]
  have hω2 : (ω : Ord) ^ (2 : Ord) = ω * ω := by
    rw [show (2 : Ord) = 1 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
  rw [hω2]
  have h1 : (ω : Ord) * ((k + 1 : ℕ) : Ord) + (n : Ord) < ω * ((k + 2 : ℕ) : Ord) := by
    have hstep : (ω : Ord) * ((k + 2 : ℕ) : Ord) = ω * ((k + 1 : ℕ) : Ord) + ω := by
      rw [show (k + 2 : ℕ) = (k + 1) + 1 by omega, Nat.cast_succ, mul_add_one]
    rw [hstep]
    exact (add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 n)
  exact h1.trans (mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 (k + 2)) omega0_pos)

theorem T2_lt_omega_pow_omega_sq (k n : ℕ) : T2 k n < coreBound * ω ^ (ω ^ (2 : Ord)) :=
  (T2_lt_L2_succ k n).trans (L2_lt_omega_pow_omega_sq k (n + 1))

theorem exists_T2_gt_of_lt_omega_pow_omega_sq {x : Ord}
    (hx : x < coreBound * ω ^ (ω ^ (2 : Ord))) : ∃ k : ℕ, x < T2 k 0 := by
  have hω2 : (ω : Ord) ^ (2 : Ord) = ⨆ k : ℕ, ω * ((k + 1 : ℕ) : Ord) := by
    apply le_antisymm
    · rw [show (2 : Ord) = 1 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
      have hmul : (ω : Ord) * ω = ⨆ k : ℕ, ω * (k : Ord) := by simp
      rw [hmul]
      refine Ordinal.iSup_le fun k => ?_
      exact (mul_le_mul_right (Nat.cast_le.2 (Nat.le_succ k)) ω).trans
        (Ordinal.le_iSup (fun j : ℕ => ω * ((j + 1 : ℕ) : Ord)) k)
    · refine Ordinal.iSup_le fun k => ?_
      rw [show (2 : Ord) = 1 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
      exact mul_le_mul_right (Ordinal.natCast_lt_omega0 (k + 1)).le ω
  have hsup : coreBound * ω ^ (ω ^ (2 : Ord)) = ⨆ k : ℕ, L2 k 0 := by
    rw [hω2, (Ordinal.isNormal_opow one_lt_omega0).map_iSup (Ordinal.bddAbove_of_small),
      (Ordinal.isNormal_mul_right coreBound_pos).map_iSup (Ordinal.bddAbove_of_small)]
    simp [L2]
  rw [hsup, Ordinal.lt_iSup_iff] at hx
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, hk.trans (L2_lt_T2 k 0)⟩

theorem L2_add_T_sub_L (k n m : ℕ) : L2 k n + (T m - L m) = Bbase2 k n 0 m := by
  cases m with
  | zero => simp [T_zero, L_zero, Bbase2]
  | succ m =>
    rw [T_eq_L_add (m + 1), Ordinal.add_sub_cancel]
    simp [Bbase2, B2]

theorem L2_add_T2_sub_L2_block (k n r m : ℕ) :
    L2 k n + (T2 r m - L2 r m) = Bbase2 k n (r + 1) m := by
  cases m with
  | zero =>
    have hsub : T2 r 0 - L2 r 0 = coreBound * (ω * ((r + 1 : ℕ) : Ord)) + 1 := by
      simp only [T2, P2, M2, add_assoc]
      exact Ordinal.add_sub_cancel _ _
    rw [hsub]
    simp [Bbase2, M2, add_assoc]
  | succ m =>
    have hsub : T2 r (m + 1) - L2 r (m + 1) =
        coreBound * (ω * ((r + 1 : ℕ) : Ord) + ((m + 1 : ℕ) : Ord)) := by
      simp only [T2, P2]
      exact Ordinal.add_sub_cancel _ _
    rw [hsub]
    simp [Bbase2, B2]

theorem L2_add_T2_sub_L2_post (k n j : ℕ) :
    L2 k n + (T2 k j - L2 k j) = P2 k n j := by
  cases j with
  | zero =>
    have hsub : T2 k 0 - L2 k 0 = coreBound * (ω * ((k + 1 : ℕ) : Ord)) + 1 := by
      simp only [T2, P2, M2, add_assoc]
      exact Ordinal.add_sub_cancel _ _
    rw [hsub]
    simp [P2, M2, add_assoc]
  | succ j =>
    have hsub : T2 k (j + 1) - L2 k (j + 1) =
        coreBound * (ω * ((k + 1 : ℕ) : Ord) + ((j + 1 : ℕ) : Ord)) := by
      simp only [T2, P2]
      exact Ordinal.add_sub_cancel _ _
    rw [hsub]
    simp [P2]

theorem exists_B2_gt_of_lt_M2 (k n i : ℕ) {x : Ord} (hx : x < M2 k n i) :
    ∃ m : ℕ, x < B2 k n i m := by
  have hsup : M2 k n i = ⨆ m : ℕ, B2 k n i m := by
    apply le_antisymm
    · have hM : M2 k n i = L2 k n + coreBound * (ω * (i : Ord) + ω) := by
        simp only [M2, Nat.cast_succ, mul_add_one]
      rw [hM]
      have hmul : coreBound * (ω * (i : Ord) + ω) =
          ⨆ m : ℕ, coreBound * (ω * (i : Ord) + ((m + 1 : ℕ) : Ord)) := by
        apply le_antisymm
        · rw [mul_add]
          have h1 : coreBound * ω = ⨆ m : ℕ, coreBound * ((m + 1 : ℕ) : Ord) := by
            apply le_antisymm
            · have : coreBound * ω = ⨆ m : ℕ, coreBound * (m : Ord) := by simp
              rw [this]
              exact Ordinal.iSup_le fun m =>
                (mul_le_mul_right (Nat.cast_le.2 (Nat.le_succ m)) coreBound).trans
                  (Ordinal.le_iSup (fun j : ℕ => coreBound * ((j + 1 : ℕ) : Ord)) m)
            · exact Ordinal.iSup_le fun m =>
                mul_le_mul_right (Ordinal.natCast_lt_omega0 (m + 1)).le coreBound
          rw [h1, (Ordinal.isNormal_add_right _).map_iSup (Ordinal.bddAbove_of_small)]
          exact Ordinal.iSup_le fun m => by
            rw [← mul_add]
            exact Ordinal.le_iSup (fun j : ℕ => coreBound * (ω * (i : Ord) + ((j + 1 : ℕ) : Ord))) m
        · exact Ordinal.iSup_le fun m =>
            mul_le_mul_right ((add_le_add_iff_left _).2 (Ordinal.natCast_lt_omega0 (m + 1)).le) coreBound
      rw [hmul, (Ordinal.isNormal_add_right _).map_iSup (Ordinal.bddAbove_of_small)]
      exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun j => B2 k n i j) m
    · exact Ordinal.iSup_le fun m => (B2_lt_M2 k n i m).le
  rw [hsup, Ordinal.lt_iSup_iff] at hx
  exact hx

theorem M2_isSuccLimit (k n i : ℕ) : Order.IsSuccLimit (M2 k n i) := by
  refine ⟨not_isMin_iff.2 ⟨0, (L2_pos k n).trans (L2_lt_M2 k n i)⟩, fun b hb => ?_⟩
  obtain ⟨m, hm⟩ := exists_B2_gt_of_lt_M2 k n i hb.1
  exact hb.2 hm (B2_lt_M2 k n i m)

/-! ### 1. Universal `WallLimit` & `P3ChainFork` Engine -/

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
  have hH1_lt : H + 1 < coreBound := coreBound_isSuccLimit.add_one_lt hH_lt
  have h1' : rows 1 (base + a) (base + (H + 1)) := by
    rw [hua]
    exact rows1_between hR
      (by rw [← hua]; exact (add_le_add_iff_left base).2 (haH.trans (lt_add_one H).le))
      (((add_lt_add_iff_left base).2 hH1_lt).le.trans hz) h1
  have h1a : rows 1 a (H + 1) := (hshift ha0 (haH.trans (lt_add_one H).le) hH1_lt).1.1 h1'
  exact hH_hw a haH (H + 1) (lt_add_one H) h1a

/-- A `WallLimit rows L` is a positive ordinal `L` below which `ShiftWall`s `W ≥ coreBound` with
`W * 2 < L` are cofinal. This unifies `X * ω` and `⨆ n, T2 k n`. -/
private structure WallLimit (rows : Rows) (L : Ord) : Prop where
  pos : (0 : Ord) < L
  cofinal : ∀ x < L, ∃ W : Ord, ShiftWall rows W ∧ coreBound ≤ W ∧ x < W ∧ W * 2 < L

private theorem WallLimit.of_mul_omega (hR : presents (· ≤ 2) false rows) {X : Ord}
    (hX : ShiftWall rows X) (hXc : coreBound ≤ X) : WallLimit rows (X * ω) := by
  have hX0 : 0 < X := coreBound_pos.trans_le hXc
  refine ⟨mul_pos hX0 omega0_pos, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := exists_mul_nat_lt_of_lt_mul_omega hx
  refine ⟨X * ((r + 1 : ℕ) : Ord), hX.mul_nat hR (r + 1), ?_, ?_, ?_⟩
  · exact hXc.trans (Ordinal.le_mul_left X (by rw [← Nat.cast_zero]; exact Nat.cast_lt.2 (Nat.succ_pos r)))
  · exact hr.trans (mul_lt_mul_of_pos_left (Nat.cast_lt.2 (Nat.lt_succ_self r)) hX0)
  · have h2 : X * ((r + 1 : ℕ) : Ord) * 2 = X * ((2 * (r + 1) : ℕ) : Ord) := by
      rw [mul_assoc, Nat.mul_comm]; push_cast; rfl
    rw [h2]
    exact mul_nat_lt_mul_omega hX0 (2 * (r + 1))

private theorem WallLimit.of_iSup {L : Ord} (hL0 : 0 < L) (W : ℕ → Ord)
    (hwall : ∀ n, ShiftWall rows (W n)) (hc : ∀ n, coreBound ≤ W n)
    (h2 : ∀ n, W n * 2 < L) (hcof : ∀ x < L, ∃ n, x < W n) :
    WallLimit rows L :=
  ⟨hL0, fun x hx => by obtain ⟨n, hn⟩ := hcof x hx; exact ⟨W n, hwall n, hc n, hn, h2 n⟩⟩

private theorem WallLimit.coreBound_le {L : Ord} (hL : WallLimit rows L) : coreBound ≤ L := by
  obtain ⟨W, _, hWc, _, hW2⟩ := hL.cofinal 0 hL.pos
  have hW0 : 0 < W := coreBound_pos.trans_le hWc
  have hWle : W ≤ W * 2 := Ordinal.le_mul_left W (by norm_num)
  exact hWc.trans (hWle.trans hW2.le)

private theorem WallLimit.const_lt {L : Ord} (hL : WallLimit rows L)
    {u p q : Ord} (hu : u < L) (hp : L ≤ p) (hq : L ≤ q) :
    rows 1 u p ↔ rows 1 u q := by
  obtain ⟨W, hW, hWc, huW, hW2⟩ := hL.cofinal u hu
  have hWlt : W < L := (Ordinal.le_mul_left W (by norm_num : (0 : Ord) < 2)).trans_lt hW2
  exact (hW u huW.le).1 p q (hWlt.trans_le hp) (hWlt.trans_le hq)

private theorem WallLimit.no_rowTwo_crossing {L : Ord} (hL : WallLimit rows L)
    {u z : Ord} (hu : u < L) (hz : L ≤ z) : ¬ rows 2 u z := by
  obtain ⟨W, hW, _, huW, hW2⟩ := hL.cofinal u hu
  have hWlt : W < L := (Ordinal.le_mul_left W (by norm_num : (0 : Ord) < 2)).trans_lt hW2
  exact (hW u huW.le).2 z (hWlt.trans_le hz)

private theorem WallLimit.cofinal_finset {L : Ord} (hL : WallLimit rows L)
    (S : Finset Ord) (hS : ∀ x ∈ S, x < L) :
    ∃ W : Ord, ShiftWall rows W ∧ coreBound ≤ W ∧ (∀ x ∈ S, x < W) ∧ W * 2 < L := by
  by_cases hne : S.Nonempty
  · let m := S.max' hne
    obtain ⟨W, hW, hWc, hmW, hW2⟩ := hL.cofinal m (hS m (Finset.max'_mem S hne))
    exact ⟨W, hW, hWc, fun x hx => (Finset.le_max' S x hx).trans_lt hmW, hW2⟩
  · obtain ⟨W, hW, hWc, _, hW2⟩ := hL.cofinal 0 hL.pos
    exact ⟨W, hW, hWc, fun x hx => absurd ⟨x, hx⟩ hne, hW2⟩

private theorem one_lt_coreBound : (1 : Ord) < coreBound :=
  lt_of_lt_of_le (by simp) omega0_le_coreBound

private theorem WallLimit.rowOne_all (hR : presents (· ≤ 2) false rows) {L : Ord}
    (hL : WallLimit rows L) {y : Ord} (hy : L ≤ y) : rows 1 L y := by
  rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection]
  refine ⟨hy, fun F _ => ?_⟩
  let Flow := F.filter (fun x => x < L)
  let Fhi := F.filter (fun x => L ≤ x)
  obtain ⟨W, hW, hWc, hFlowW, hW2⟩ := hL.cofinal_finset Flow (fun x hx => (Finset.mem_filter.1 hx).2)
  have hWlt : W < L := (Ordinal.le_mul_left W (by norm_num : (0 : Ord) < 2)).trans_lt hW2
  obtain ⟨g, hg_lt, hg_match⟩ := RnBeyondCore.finset_copy_in_core hR Fhi
  have h1_mem : (1 : Ord) ∈ RnUnmarkedCore313.unmarkedMaxima := by
    rw [← RnKappaIndex.canonicalRange_two_eq]
    exact (RnKappaIndex.mem_canonicalRange_iff hR).2
      ⟨one_lt_coreBound, by simpa using RnBeyondCore.hardWall_add_one hR (RnSerialCalibration.hardWall_zero hR)⟩
  have h1_wall : HardWall rows 1 := by
    simpa using RnBeyondCore.hardWall_add_one hR (RnSerialCalibration.hardWall_zero hR)
  let f : Ord → Ord := fun x => if x < L then x else W + (1 + g x)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxl : x < L
    · simp only [f, if_pos hxl]; exact hxl
    · simp only [f, if_neg hxl]
      have hxhi : x ∈ Fhi := Finset.mem_filter.2 ⟨hx, not_lt.1 hxl⟩
      have h1g : 1 + g x < coreBound :=
        RnUnmarkedCore313.add_lt_coreBound_of_hardWall h1_mem (hg_lt x hxhi)
      have hstep : W + (1 + g x) < W * 2 := by
        rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]
        exact (add_lt_add_iff_left W).2 (h1g.trans_le hWc)
      exact hstep.trans hW2
  · intro x _ hxl; simp only [f, if_pos hxl]
  · apply preservesPattern_of_lt hR
    intro a ha b hb hab
    by_cases hal : a < L <;> by_cases hbl : b < L
    · simp only [f, if_pos hal, if_pos hbl]; exact ⟨hab, trivial, trivial⟩
    · simp only [f, if_pos hal, if_neg hbl]
      have haW : a < W := hFlowW a (Finset.mem_filter.2 ⟨ha, hal⟩)
      have h1g_pos : (0 : Ord) < 1 + g b := zero_lt_one.trans_le le_self_add
      have hfb_gt : W < W + (1 + g b) := lt_add_of_pos_right W h1g_pos
      have hb_gt : W < b := hWlt.trans_le (not_lt.1 hbl)
      exact ⟨haW.trans hfb_gt, (hW a haW.le).1 _ _ hfb_gt hb_gt,
        iff_of_false ((hW a haW.le).2 _ hfb_gt) ((hW a haW.le).2 _ hb_gt)⟩
    · exact absurd (hab.trans hbl) hal
    · simp only [f, if_neg hal, if_neg hbl]
      have hahi : a ∈ Fhi := Finset.mem_filter.2 ⟨ha, not_lt.1 hal⟩
      have hbhi : b ∈ Fhi := Finset.mem_filter.2 ⟨hb, not_lt.1 hbl⟩
      have hm := hg_match a hahi b hbhi hab
      have h1a_pos : (0 : Ord) < 1 + g a := zero_lt_one.trans_le le_self_add
      have h1ab : 1 + g a < 1 + g b := (add_lt_add_iff_left 1).2 hm.1
      refine ⟨(add_lt_add_iff_left W).2 h1ab, ?_, ?_⟩
      · rw [(hW.shift hR h1a_pos h1ab.le).1,
          RnSerialCalibration.shift_row hR h1_wall (Or.inl rfl) hm.1.le]
        exact hm.2.1
      · rw [(hW.shift hR h1a_pos h1ab.le).2,
          RnSerialCalibration.shift_row hR h1_wall (Or.inr rfl) hm.1.le]
        exact hm.2.2

private theorem WallLimit.noShort_above (hR : presents (· ≤ 2) false rows) {L base d : Ord}
    (hL : WallLimit rows L) (hbd : base < d) (hdt : d < base + coreBound)
    (hC : ∀ u ≤ base, ∀ p q, base < p → p < d → base < q → q < d →
      (rows 1 u p ↔ rows 1 u q) ∧ (rows 2 u p ↔ rows 2 u q)) :
    ¬ rows 2 L d := by
  intro h2
  let δ := d - base
  have hbd_eq : base + δ = d := Ordinal.add_sub_cancel_of_le hbd.le
  have hδ_lt : δ < coreBound := by rw [← add_lt_add_iff_left base, hbd_eq]; exact hdt
  obtain ⟨H, hHmem, hδH⟩ := RnUnmarkedCore313.unmarkedMaxima_cofinal_coreBound hδ_lt
  obtain ⟨c, hc, hHc⟩ := hHmem
  have hval : valueIs rows 2 c (RnCarlson313.value c) :=
    RnCarlson313.transfer (fun k hk x y _ hy => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · exact hR.1 x y
      · rw [(RnWilken313.agree hR).1]; exact (RnCoreConverse313.agreement x y hy).1
      · rw [(RnWilken313.agree hR).2]; exact (RnCoreConverse313.agreement x y hy).2) hc
  have hH_lt_core : RnCarlson313.value c < coreBound := by
    rw [hHc]
    exact RnKappaIndex.canonical_lt_coreBound
      ⟨H, by rw [RnKappaIndex.canonicalRange_two_eq]; exact ⟨c, hc, hHc⟩⟩
  have h1_mem : (1 : Ord) ∈ RnUnmarkedCore313.unmarkedMaxima := by
    rw [← RnKappaIndex.canonicalRange_two_eq]
    exact (RnKappaIndex.mem_canonicalRange_iff hR).2
      ⟨one_lt_coreBound, by simpa using RnBeyondCore.hardWall_add_one hR (RnSerialCalibration.hardWall_zero hR)⟩
  have h1_wall : HardWall rows 1 := by
    simpa using RnBeyondCore.hardWall_add_one hR (RnSerialCalibration.hardWall_zero hR)
  obtain ⟨g0, hg0_cov, hg0_max⟩ := hval.1
  let n := size c
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hval0 : RnCarlson313.value c = 0 := by
      have hge := hg0_max.1
      obtain ⟨i, hi⟩ := hge
      exact absurd i.isLt (by omega)
    rw [hHc] at hval0
    have hδ0 : 0 < δ := by rw [← add_lt_add_iff_left base, add_zero, hbd_eq]; exact hbd
    exact (hδ0.trans_le hδH).ne' hval0
  let P : Fin n → Fin n → Prop := fun i j => rel c 1 i.val j.val
  let Q : Fin n → Fin n → Prop := fun i j => rel c 2 i.val j.val
  have h2w : Alexander313.Wilken.PureRelations.R2 L d := by rwa [(RnWilken313.agree hR).2] at h2
  have hcof : ∀ w < L, ∃ Y : Finset Ord, (∀ y ∈ Y, w < y ∧ y < L) ∧
      ∃ hcard : (∅ ∪ Y).card = n,
        ∀ i j : Fin n,
          (P i j → Alexander313.Wilken.PureRelations.R1
            ((∅ ∪ Y).orderEmbOfFin hcard i) ((∅ ∪ Y).orderEmbOfFin hcard j)) ∧
          (Q i j → Alexander313.Wilken.PureRelations.R2
            ((∅ ∪ Y).orderEmbOfFin hcard i) ((∅ ∪ Y).orderEmbOfFin hcard j)) := by
    intro w hw
    obtain ⟨W, hW, hWc, hww, hW2⟩ := hL.cofinal w hw
    let f : Fin n → Ord := fun i => W + (1 + g0 i)
    have hf_mono : StrictMono f := fun i j hij =>
      (add_lt_add_iff_left W).2 ((add_lt_add_iff_left 1).2 (hg0_cov.1 hij))
    let Y := Finset.univ.image f
    refine ⟨Y, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.1 hy with ⟨i, -, rfl⟩
      have h1g_pos : (0 : Ord) < 1 + g0 i := zero_lt_one.trans_le le_self_add
      have hgi_lt : g0 i < coreBound := (hg0_max.2 ⟨i, rfl⟩).trans_lt hH_lt_core
      have h1g_lt : 1 + g0 i < coreBound :=
        RnUnmarkedCore313.add_lt_coreBound_of_hardWall h1_mem hgi_lt
      refine ⟨hww.trans (lt_add_of_pos_right W h1g_pos), ?_⟩
      have hstep : W + (1 + g0 i) < W * 2 := by
        rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]
        exact (add_lt_add_iff_left W).2 (h1g_lt.trans_le hWc)
      exact hstep.trans hW2
    · have hcard : (∅ ∪ Y).card = n := by
        simp [Y, Finset.card_image_of_injective _ hf_mono.injective]
      refine ⟨hcard, fun i j => ?_⟩
      have hev : ∀ t : Fin n, (∅ ∪ Y).orderEmbOfFin hcard t = f t := fun t => by
        have := Finset.orderEmbOfFin_unique hcard (f := f) (fun s => by simp [Y]) hf_mono
        exact (congrArg (fun e => e t) this).symm
      rw [hev i, hev j, ← (RnWilken313.agree hR).1, ← (RnWilken313.agree hR).2]
      constructor
      · intro hP
        have hr := hg0_cov.2 1 (by decide) i j hP
        have hle := rows_le hR (by decide) hr
        have h1pos : (0 : Ord) < 1 + g0 i := zero_lt_one.trans_le le_self_add
        have h1le : 1 + g0 i ≤ 1 + g0 j := (add_le_add_iff_left 1).2 hle
        rw [(hW.shift hR h1pos h1le).1,
          RnSerialCalibration.shift_row hR h1_wall (Or.inl rfl) hle]
        exact hr
      · intro hQ
        have hr := hg0_cov.2 2 le_rfl i j hQ
        have hle := rows_le hR (by decide) hr
        have h1pos : (0 : Ord) < 1 + g0 i := zero_lt_one.trans_le le_self_add
        have h1le : 1 + g0 i ≤ 1 + g0 j := (add_le_add_iff_left 1).2 hle
        rw [(hW.shift hR h1pos h1le).2,
          RnSerialCalibration.shift_row hR h1_wall (Or.inr rfl) hle]
        exact hr
  obtain ⟨Y, hY, hcard, hrel⟩ :=
    RnSignedCovering313.cofinal h2w ∅ (fun _ h => absurd h (by simp)) n P Q hcof base hbd
  let emb := (∅ ∪ Y).orderEmbOfFin hcard
  have hemb_mem : ∀ i : Fin n, emb i ∈ Y := fun i =>
    (Finset.mem_union.1 ((∅ ∪ Y).orderEmbOfFin_mem hcard i)).resolve_left (by simp)
  let g1 : Fin n → Ord := fun i => emb i - base
  have hg1_cov : covers rows 2 c g1 := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hbi : base < emb i := (hY _ (hemb_mem i)).1
      exact RnAnFamily.sub_lt_sub_of_le hbi.le (emb.strictMono hij)
    · intro k hk i j hrel_c
      have hbi : base < emb i := (hY _ (hemb_mem i)).1
      have hbj : base < emb j := (hY _ (hemb_mem j)).1
      have hdj : emb j < d := (hY _ (hemb_mem j)).2
      have hei : base + g1 i = emb i := Ordinal.add_sub_cancel_of_le hbi.le
      have hej : base + g1 j = emb j := Ordinal.add_sub_cancel_of_le hbj.le
      have hgi0 : 0 < g1 i := by rw [← add_lt_add_iff_left base, add_zero, hei]; exact hbi
      have hgij : g1 i ≤ g1 j := by
        have hij : i ≤ j := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · have hr := hg0_cov.2 0 (by decide) i j hrel_c
            rw [hR.1] at hr
            exact hg0_cov.1.le_iff_le.1 hr
          · have hr := hg0_cov.2 1 (by decide) i j hrel_c
            exact hg0_cov.1.le_iff_le.1 (rows_le hR (by decide) hr)
          · have hr := hg0_cov.2 2 le_rfl i j hrel_c
            exact hg0_cov.1.le_iff_le.1 (rows_le hR (by decide) hr)
        rcases hij.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (RnAnFamily.sub_lt_sub_of_le hbi.le (emb.strictMono hlt)).le
      have hsh := shift_of_const_on hR hgi0 hgij fun u hu p q hp hp' hq hq' =>
        hC u hu p q hp (hp'.trans_lt (hej ▸ hdj)) hq (hq'.trans_lt (hej ▸ hdj))
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · rw [hR.1]; exact hgij
      · rw [← hsh.1, hei, hej, (RnWilken313.agree hR).1]; exact (hrel i j).1 hrel_c
      · rw [← hsh.2, hei, hej, (RnWilken313.agree hR).2]; exact (hrel i j).2 hrel_c
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ g1 hne_fin
  have hge : RnCarlson313.value c ≤ g1 m := by
    have hmax : IsGreatest (Set.range g1) (g1 m) :=
      ⟨⟨m, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hm i (Finset.mem_univ i)⟩
    exact hval.2 ⟨g1, hg1_cov, hmax⟩
  have hlt : g1 m < δ := by
    rw [← add_lt_add_iff_left base, Ordinal.add_sub_cancel_of_le (hY _ (hemb_mem m)).1.le, hbd_eq]
    exact (hY _ (hemb_mem m)).2
  rw [hHc] at hge
  exact hlt.not_ge (hδH.trans hge)

/-- Universal `rows 2 L (L + (T' - L') + coreBound)` transfer for any `WallLimit rows L` and
earlier `ShiftWall` `T'` with `L' ≤ T'` and `T' + coreBound < L`. -/
private theorem WallLimit.rowTwo_of_prefix_iso (hR : presents (· ≤ 2) false rows)
    {L L' T' : Ord} (hL : WallLimit rows L)
    (hL'_pos : 0 < L') (hL'_le_T' : L' ≤ T') (hT'_lt : T' + coreBound < L)
    (hT'_wall : ShiftWall rows T')
    (hL'_rowOne : ∀ {y}, L' ≤ y → rows 1 L' y)
    (hL'_const : ∀ {u p q}, u < L' → L' ≤ p → L' ≤ q → (rows 1 u p ↔ rows 1 u q))
    (hL'_noCross : ∀ {u z}, u < L' → L' ≤ z → ¬ rows 2 u z)
    (hL'_no_above : ∀ {u z}, L' < u → u ≤ T' → T' < z → ¬ rows 1 u z)
    (hL_no_above : ∀ {u z}, L < u → u ≤ L + (T' - L') → L + (T' - L') < z → ¬ rows 1 u z)
    (hno_inner2 : ∀ {d}, 0 < d → d < coreBound → ¬ rows 2 L (L + (T' - L') + d))
    (hblk : ∀ {a b}, 0 < a → a ≤ b → b < coreBound →
      (rows 1 (L + (T' - L') + a) (L + (T' - L') + b) ↔ rows 1 a b) ∧
      (rows 2 (L + (T' - L') + a) (L + (T' - L') + b) ↔ rows 2 a b))
    (hiso : ∀ {α β}, α < β → β < (T' - L') + coreBound →
      (rows 1 (L + α) (L + β) ↔ rows 1 (L' + α) (L' + β)) ∧
      (rows 2 (L + α) (L + β) ↔ rows 2 (L' + α) (L' + β))) :
    rows 2 L (L + (T' - L') + coreBound) := by
  let Δ := T' - L'
  let base := L + Δ
  let top := base + coreBound
  have hΔ_eq : L' + Δ = T' := Ordinal.add_sub_cancel_of_le hL'_le_T'
  have hL_le_base : L ≤ base := le_self_add
  have hL_rowOne : ∀ {y}, L ≤ y → rows 1 L y := fun hy => hL.rowOne_all hR hy
  rw [(RnWilken313.agree hR).2]
  refine R2_of_finiteExtensionReflection L top (hL_le_base.trans le_self_add) fun F hF => ?_
  let S : Finset Ord := insert (T' + coreBound) (F.filter (· < L))
  have hS_lt : ∀ x ∈ S, x < L := fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact hT'_lt
    · exact (Finset.mem_filter.1 hx').2
  obtain ⟨W, hW, hWc, hSW, hW2⟩ := hL.cofinal_finset S hS_lt
  have hW_lt_L : W < L := (Ordinal.le_mul_left W (by norm_num : (0 : Ord) < 2)).trans_lt hW2
  have hT'_core_lt_W : T' + coreBound < W := hSW _ (Finset.mem_insert_self _ _)
  have hW_top_lt : W + (T' + coreBound) < L := by
    have hsum : W + (T' + coreBound) < W * 2 := by
      rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]
      exact (add_lt_add_iff_left W).2 hT'_core_lt_W
    exact hsum.trans hW2
  have hm : ∀ x ∈ F.filter (· < L), x < W := fun x hx => hSW x (Finset.mem_insert_of_mem hx)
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
      · simp only [fold, if_pos hxL, if_pos hyL]; exact ⟨hxy, trivial, trivial⟩
      · simp only [fold, if_pos hxL, if_neg (not_lt.2 hLy)]
        have hWlt : W < W + (L' + (y - L)) :=
          lt_add_of_pos_right W (hL'_pos.trans_le le_self_add)
        have hWlt_y : W < y := hW_lt_L.trans_le hLy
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
      exact ⟨(add_lt_add_iff_left W).2 hL'_lt, hsh.1.trans hiso'.1.symm, hsh.2.trans hiso'.2.symm⟩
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
    · exact hL.pos
    · rcases Finset.mem_image.1 hd' with ⟨x, hx, rfl⟩
      exact (Ordinal.sub_le.2 le_add_self).trans_lt (hG x (Finset.mem_filter.1 hx).1)
  have hcL : coreBound ≤ L := hL.coreBound_le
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
      rw [hWa, hw'] at shw; rw [hWa, hz'] at shz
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
      · simp only [unf, if_pos hx1, if_pos hy1]; exact ⟨hxy, trivial, trivial⟩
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
        · simp only [unf, if_neg hx1, if_neg hy1, if_pos hx2, if_pos hy2]
          have hαβ : x - (W + L') < y - (W + L') := RnAnFamily.sub_lt_sub_of_le hxl hxy
          have hβΔ : y - (W + L') ≤ Δ := by
            rw [← add_le_add_iff_left (W + L'), Ordinal.add_sub_cancel_of_le hyl, add_assoc, hΔ_eq]
            exact hy2
          have hβtop : y - (W + L') < Δ + coreBound :=
            hβΔ.trans_lt (lt_add_of_pos_right Δ coreBound_pos)
          have hL'x : W + (L' + (x - (W + L'))) = x := by
            rw [← add_assoc]; exact Ordinal.add_sub_cancel_of_le hxl
          have hL'y : W + (L' + (y - (W + L'))) = y := by
            rw [← add_assoc]; exact Ordinal.add_sub_cancel_of_le hyl
          have hL'α_pos : 0 < L' + (x - (W + L')) := hL'_pos.trans_le le_self_add
          have hL'_le : L' + (x - (W + L')) ≤ L' + (y - (W + L')) :=
            (add_le_add_iff_left L').2 hαβ.le
          have hsh := hW.shift hR hL'α_pos hL'_le
          rw [hL'x, hL'y] at hsh
          have hiso' := hiso hαβ hβtop
          exact ⟨(add_lt_add_iff_left L).2 hαβ, hiso'.1.trans hsh.1.symm, hiso'.2.trans hsh.2.symm⟩
        · have hyWT : WT < y := not_le.1 hy2
          simp only [unf, if_neg hx1, if_neg hy1, if_pos hx2, if_neg hy2]
          have hsub_pos : 0 < y - WT := by
            rw [← add_lt_add_iff_left WT, add_zero, Ordinal.add_sub_cancel_of_le hyWT.le]; exact hyWT
          have hp_pos : 0 < p (y - WT) := by
            rw [← hp0]; exact (hp_pres.2.1 0 hD0 _ (hDm y hy hyWT.le)).2 hsub_pos
          have hp_lt_c : p (y - WT) < coreBound := hp_lt _ (hDm y hy hyWT.le)
          have hα_le : x - (W + L') ≤ Δ := by
            rw [← add_le_add_iff_left (W + L'), Ordinal.add_sub_cancel_of_le hxl, add_assoc, hΔ_eq]
            exact hx2
          have hlt' : L + (x - (W + L')) < base + p (y - WT) :=
            ((add_le_add_iff_left L).2 hα_le).trans_lt (lt_add_of_pos_right base hp_pos)
          rcases hxl.eq_or_lt with rfl | hxl_lt
          · simp only [Ordinal.sub_self, add_zero] at hlt' ⊢
            have h1_L : rows 1 L (base + p (y - WT)) :=
              hL_rowOne (hL_le_base.trans le_self_add)
            have h1_R : rows 1 (W + L') y := by
              have hW_le_y : W ≤ y := le_self_add.trans hyl
              have hy' : W + (y - W) = y := Ordinal.add_sub_cancel_of_le hW_le_y
              have hL'y' : L' ≤ y - W := by rw [← add_le_add_iff_left W, hy']; exact hyl
              rw [← hy']; exact (hW.shift hR hL'_pos hL'y').1.2 (hL'_rowOne hL'y')
            have h2_L : ¬ rows 2 L (base + p (y - WT)) := hno_inner2 hp_pos hp_lt_c
            have h2_R : ¬ rows 2 (W + L') y := (hWT_wall (W + L') hx2).2 y hyWT
            exact ⟨hlt', iff_of_true h1_L h1_R, iff_of_false h2_L h2_R⟩
          · have hα_pos : 0 < x - (W + L') := by
              rw [← add_lt_add_iff_left (W + L'), add_zero, Ordinal.add_sub_cancel_of_le hxl]
              exact hxl_lt
            have h1_L : ¬ rows 1 (L + (x - (W + L'))) (base + p (y - WT)) :=
              hL_no_above (lt_add_of_pos_right L hα_pos) ((add_le_add_iff_left L).2 hα_le)
                (lt_add_of_pos_right base hp_pos)
            have h1_R : ¬ rows 1 x y := by
              have hW_le_x : W ≤ x := le_self_add.trans hxl
              have hW_le_y : W ≤ y := le_self_add.trans hyl
              let x' := x - W; let y' := y - W
              have hx' : W + x' = x := Ordinal.add_sub_cancel_of_le hW_le_x
              have hy' : W + y' = y := Ordinal.add_sub_cancel_of_le hW_le_y
              have hL'x' : L' < x' := by rw [← add_lt_add_iff_left W, hx']; exact hxl_lt
              have hx'T' : x' ≤ T' := by rw [← add_le_add_iff_left W, hx']; exact hx2
              have hT'y' : T' < y' := by rw [← add_lt_add_iff_left W, hy']; exact hyWT
              intro h1xy
              exact hL'_no_above hL'x' hx'T' hT'y'
                ((hW.shift hR (hL'_pos.trans hL'x') (hx'T'.trans hT'y'.le)).1.1 (by rwa [hx', hy']))
            exact ⟨hlt', iff_of_false h1_L h1_R,
              iff_of_false (fun r => h1_L (rows2_rows1 hR r)) (fun r => h1_R (rows2_rows1 hR r))⟩
      · have hxWT : WT < x := not_le.1 hx2
        have hyWT : WT < y := hxWT.trans hxy
        have hy2 : ¬ y ≤ WT := not_le.2 hyWT
        simp only [unf, if_neg hx1, if_neg hy1, if_neg hx2, if_neg hy2]
        let dx := x - WT; let dy := y - WT
        have hdx_eq : WT + dx = x := Ordinal.add_sub_cancel_of_le hxWT.le
        have hdy_eq : WT + dy = y := Ordinal.add_sub_cancel_of_le hyWT.le
        have hdx0 : 0 < dx := by rw [← add_lt_add_iff_left WT, add_zero, hdx_eq]; exact hxWT
        have hdxy : dx < dy := RnAnFamily.sub_lt_sub_of_le hxWT.le hxy
        have hdxD : dx ∈ D := hDm x hx hxWT.le
        have hdyD : dy ∈ D := hDm y hy hyWT.le
        have hpx0 : 0 < p dx := by rw [← hp0]; exact (hp_pres.2.1 0 hD0 dx hdxD).2 hdx0
        have hpxy : p dx < p dy := (hp_pres.2.1 dx hdxD dy hdyD).2 hdxy
        have hpyB : p dy < coreBound := hp_lt dy hdyD
        have hsh_L := hblk hpx0 hpxy.le hpyB
        have hsh_R := hWT_wall.shift hR hdx0 hdxy.le
        rw [hdx_eq, hdy_eq] at hsh_R
        have hr1_p : rows 1 (p dx) (p dy) ↔ rows 1 dx dy := by
          rw [(RnWilken313.agree hR).1]; exact hp_pres.2.2.1 dx hdxD dy hdyD
        have hr2_p : rows 2 (p dx) (p dy) ↔ rows 2 dx dy := by
          rw [(RnWilken313.agree hR).2]; exact hp_pres.2.2.2 dx hdxD dy hdyD
        exact ⟨(add_lt_add_iff_left base).2 hpxy,
          hsh_L.1.trans (hr1_p.trans hsh_R.1.symm), hsh_L.2.trans (hr2_p.trans hsh_R.2.symm)⟩
  exact ⟨unf, hunf_lt, hunf_fix, hunf_pres⟩

/-- Generic `ω`-block limit closure: given an `ω`-sequence of `<₁`-isolated `<₂`-targets `top m`
of `L` with shifted `(0, coreBound)` blocks `(base_m m, top m)` converging to `M`, proves
`L <₂ M`, unique pred `L`, sharp `P₃` (`M <₁ M + 1` and no `<₁` above `M + 1`), and no `<₁`
from `(L, M)` to `≥ M`. -/
private structure OmegaBlockClosed (rows : Rows) (L base M : Ord) (top : ℕ → Ord) : Prop where
  not_rowOne_lt_M : ∀ {u z : Ord}, L < u → u < M → M ≤ z → ¬ rows 1 u z
  M_rowTwo : rows 2 L M
  M_unique : ∀ {u : Ord}, u < M → (rows 2 u M ↔ u = L)
  M_rowOne_succ : rows 1 M (M + 1)
  M_no_rowOne_above : ∀ {z : Ord}, M + 1 < z → ¬ rows 1 M z
  no_rowOne_above_M1 : ∀ {u z : Ord}, L < u → u ≤ M + 1 → M + 1 < z → ¬ rows 1 u z
  targets_le_M1 : ∀ {y : Ord}, L < y → y ≤ M + 1 →
    (rows 2 L y ↔ (y ≤ base ∧ rows 2 L y) ∨ (∃ m : ℕ, y = top m) ∨ y = M)

private theorem close_omega_block (hR : presents (· ≤ 2) false rows)
    {L base M : Ord} {base_m top : ℕ → Ord}
    (hL_lim : ∀ x < L, x + 1 < L)
    (hL_noCross : ∀ {u z}, u < L → L ≤ z → ¬ rows 2 u z)
    (hL_le_base : L ≤ base) (hbase0 : base_m 0 = base)
    (hbase_succ : ∀ m, base_m (m + 1) = top m)
    (htop_eq : ∀ m, top m = base_m m + coreBound)
    (htop_mono : StrictMono top) (htop_lt_M : ∀ m, top m < M)
    (hcof_M : ∀ x < M, ∃ m, x < top m)
    (hno1_base : ∀ {u z}, L < u → u ≤ base → base < z → ¬ rows 1 u z)
    (hrowTwo : ∀ m, rows 2 L (top m))
    (hno1_top : ∀ m, ∀ {z}, top m < z → ¬ rows 1 (top m) z)
    (hshift : ∀ m, ∀ {a b}, 0 < a → a ≤ b → b < coreBound →
      (rows 1 (base_m m + a) (base_m m + b) ↔ rows 1 a b) ∧
      (rows 2 (base_m m + a) (base_m m + b) ↔ rows 2 a b))
    (hno_inner2 : ∀ m, ∀ y, base_m m < y → y < top m → ¬ rows 2 L y) :
    OmegaBlockClosed rows L base M top := by
  have hbase_lt_top : ∀ m, base_m m < top m := fun m => by
    rw [htop_eq m]; exact lt_add_of_pos_right _ coreBound_pos
  have hbase_lt_M : base < M := by rw [← hbase0]; exact (hbase_lt_top 0).trans (htop_lt_M 0)
  have hL_lt_M : L < M := hL_le_base.trans_lt hbase_lt_M
  have hM_lim : Order.IsSuccLimit M := by
    refine ⟨not_isMin_iff.2 ⟨0, (lt_of_le_of_lt zero_le hL_lt_M)⟩, fun b hb => ?_⟩
    obtain ⟨m, hm⟩ := hcof_M b hb.1
    exact hb.2 hm (htop_lt_M m)
  -- (a) No `<₁` from `(L, M)` to `≥ M`
  have hnot_lt_M : ∀ {u z : Ord}, L < u → u < M → M ≤ z → ¬ rows 1 u z := by
    intro u z hLu huM hMz
    rcases le_or_gt u base with hle | hgt
    · exact hno1_base hLu hle (hbase_lt_M.trans_le hMz)
    · obtain ⟨m, hm⟩ := hcof_M u huM
      let k := Nat.find (⟨m, hm⟩ : ∃ m, u < top m)
      have hk_lt : u < top k := Nat.find_spec (⟨m, hm⟩ : ∃ m, u < top m)
      have hk_ge : base_m k ≤ u := by
        cases hk_eq : k with
        | zero => rw [hbase0]; exact hgt.le
        | succ k' =>
          rw [hbase_succ k']
          exact not_lt.1 (Nat.find_min (⟨m, hm⟩ : ∃ m, u < top m) (by change k' < k; omega))
      rcases hk_ge.eq_or_lt with hEq | hLt
      · cases hk_eq : k with
        | zero => rw [hk_eq, hbase0] at hEq; exact absurd hEq hgt.ne
        | succ k' =>
          rw [hk_eq, hbase_succ k'] at hEq
          rw [← hEq]
          exact hno1_top k' ((htop_lt_M k').trans_le hMz)
      · exact no_rowOne_from_interior_core hR hLt (htop_eq k ▸ hk_lt)
          (htop_eq k ▸ (htop_lt_M k).le.trans hMz) (fun ha hab hb => hshift k ha hab hb)
  -- (b) `L <₂ M` by `rowTwo_closed`
  have hM_rowTwo : rows 2 L M := by
    refine rowTwo_closed hR (by decide) (by decide) hL_lt_M hM_lim (fun x hx => ?_)
    obtain ⟨m, hm⟩ := hcof_M x hx
    exact ⟨top m, hm, htop_lt_M m, hrowTwo m⟩
  -- (c) Unique `<₂`-pred of `M` is `L`
  have hM_uniq : ∀ {u : Ord}, u < M → (rows 2 u M ↔ u = L) := fun {u} hu => by
    constructor
    · intro h2u
      rcases lt_trichotomy u L with huL | rfl | hLu
      · exact absurd h2u (hL_noCross huL hL_lt_M.le)
      · rfl
      · exact absurd (rows2_rows1 hR h2u) (hnot_lt_M hLu hu le_rfl)
    · rintro rfl; exact hM_rowTwo
  -- (d) `M <₁ M + 1`
  have hM_succ : rows 1 M (M + 1) := by
    rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection]
    refine ⟨(lt_add_one M).le, fun F hF => ?_⟩
    let Flow := F.filter (· < M)
    have hex_m : ∃ m : ℕ, ∀ x ∈ Flow, x < top m := by
      by_cases hne : Flow.Nonempty
      · obtain ⟨m, hm⟩ := hcof_M (Flow.max' hne) (Finset.mem_filter.1 (Finset.max'_mem Flow hne)).2
        exact ⟨m, fun x hx => (Finset.le_max' Flow x hx).trans_lt hm⟩
      · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hne⟩
    obtain ⟨m, hm⟩ := hex_m
    let f : Ord → Ord := fun x => if x < M then x else top (m + 1)
    refine ⟨f, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxM : x < M
      · simp only [f, if_pos hxM]; exact hxM
      · simp only [f, if_neg hxM]; exact htop_lt_M (m + 1)
    · intro x _ hxM; simp only [f, if_pos hxM]
    · apply preservesPattern_of_lt hR
      intro a ha b hb hab
      have haM : a < M := lt_of_lt_of_le hab (Order.lt_add_one_iff.1 (hF b hb))
      by_cases hbM : b < M
      · simp only [f, if_pos haM, if_pos hbM]; exact ⟨hab, trivial, trivial⟩
      · have hb_eq : b = M := le_antisymm (Order.lt_add_one_iff.1 (hF b hb)) (not_lt.1 hbM)
        rw [hb_eq]
        simp only [f, if_pos haM, if_neg (lt_irrefl M)]
        have ham : a < top m := hm a (Finset.mem_filter.2 ⟨ha, haM⟩)
        have hlt_f : a < top (m + 1) := ham.trans (htop_mono (Nat.lt_succ_self m))
        refine ⟨hlt_f, ?_, ?_⟩
        · rcases lt_trichotomy a L with haL | rfl | hLa
          · have h1_top : rows 1 a (top (m + 1)) ↔ rows 1 a L := by
              have hltL : L ≤ top (m + 1) := hL_le_base.trans ((hbase0 ▸ (hbase_lt_top 0).le).trans
                (htop_mono.monotone (Nat.zero_le (m + 1))))
              constructor
              · intro hr; exact rows1_between hR haL.le hltL hr
              · intro hr; exact RnKappaIndex.rows1_trans hR hr (rows2_rows1 hR (hrowTwo (m + 1)))
            have h1_M : rows 1 a M ↔ rows 1 a L := by
              constructor
              · intro hr; exact rows1_between hR haL.le hL_lt_M.le hr
              · intro hr; exact RnKappaIndex.rows1_trans hR hr (rows2_rows1 hR hM_rowTwo)
            exact h1_top.trans h1_M.symm
          · exact iff_of_true (rows2_rows1 hR (hrowTwo (m + 1))) (rows2_rows1 hR hM_rowTwo)
          · have hnoR : ¬ rows 1 a M := hnot_lt_M hLa haM le_rfl
            have hnoL : ¬ rows 1 a (top (m + 1)) := by
              rcases le_or_gt a base with hle | hgt
              · exact hno1_base hLa hle ((hbase0 ▸ hbase_lt_top 0).trans_le
                  (htop_mono.monotone (Nat.zero_le (m + 1))))
              · let k := Nat.find (⟨m, ham⟩ : ∃ r, a < top r)
                have hk_lt : a < top k := Nat.find_spec (⟨m, ham⟩ : ∃ r, a < top r)
                have hk_le : k ≤ m := Nat.find_min' (⟨m, ham⟩ : ∃ r, a < top r) ham
                have hk_ge : base_m k ≤ a := by
                  cases hk_eq : k with
                  | zero => rw [hbase0]; exact hgt.le
                  | succ k' =>
                    rw [hbase_succ k']
                    exact not_lt.1 (Nat.find_min (⟨m, ham⟩ : ∃ r, a < top r) (by change k' < k; omega))
                have htop_le : top k ≤ top (m + 1) := htop_mono.monotone (hk_le.trans (Nat.le_succ m))
                rcases hk_ge.eq_or_lt with hEq | hLt
                · cases hk_eq : k with
                  | zero => rw [hk_eq, hbase0] at hEq; exact absurd hEq hgt.ne
                  | succ k' =>
                    rw [hk_eq, hbase_succ k'] at hEq; rw [← hEq]
                    exact hno1_top k' (htop_mono (by omega))
                · exact no_rowOne_from_interior_core hR hLt (htop_eq k ▸ hk_lt)
                    (htop_eq k ▸ htop_le) (fun ha' hab' hb' => hshift k ha' hab' hb')
            exact iff_of_false hnoL hnoR
        · rcases lt_trichotomy a L with haL | rfl | hLa
          · have hltL : L ≤ top (m + 1) := hL_le_base.trans ((hbase0 ▸ (hbase_lt_top 0).le).trans
              (htop_mono.monotone (Nat.zero_le (m + 1))))
            exact iff_of_false (hL_noCross haL hltL) (hL_noCross haL hL_lt_M.le)
          · exact iff_of_true (hrowTwo (m + 1)) hM_rowTwo
          · have hnoR : ¬ rows 2 a M := fun h2 => hnot_lt_M hLa haM le_rfl (rows2_rows1 hR h2)
            have hnoL : ¬ rows 2 a (top (m + 1)) := fun h2 => by
              have h1 := rows2_rows1 hR h2
              rcases le_or_gt a base with hle | hgt
              · exact hno1_base hLa hle ((hbase0 ▸ hbase_lt_top 0).trans_le
                  (htop_mono.monotone (Nat.zero_le (m + 1)))) h1
              · let k := Nat.find (⟨m, ham⟩ : ∃ r, a < top r)
                have hk_lt : a < top k := Nat.find_spec (⟨m, ham⟩ : ∃ r, a < top r)
                have hk_le : k ≤ m := Nat.find_min' (⟨m, ham⟩ : ∃ r, a < top r) ham
                have hk_ge : base_m k ≤ a := by
                  cases hk_eq : k with
                  | zero => rw [hbase0]; exact hgt.le
                  | succ k' =>
                    rw [hbase_succ k']
                    exact not_lt.1 (Nat.find_min (⟨m, ham⟩ : ∃ r, a < top r) (by change k' < k; omega))
                have htop_le : top k ≤ top (m + 1) := htop_mono.monotone (hk_le.trans (Nat.le_succ m))
                rcases hk_ge.eq_or_lt with hEq | hLt
                · cases hk_eq : k with
                  | zero => rw [hk_eq, hbase0] at hEq; exact absurd hEq hgt.ne
                  | succ k' =>
                    rw [hk_eq, hbase_succ k'] at hEq; rw [← hEq] at h1
                    exact hno1_top k' (htop_mono (by omega)) h1
                · exact no_rowOne_from_interior_core hR hLt (htop_eq k ▸ hk_lt)
                    (htop_eq k ▸ htop_le) (fun ha' hab' hb' => hshift k ha' hab' hb') h1
            exact iff_of_false hnoL hnoR
  -- (e) Sharp `P₃`: `∀ z > M + 1, ¬ rows 1 M z`
  have hM_no_above : ∀ {z : Ord}, M + 1 < z → ¬ rows 1 M z := fun {z} hz h1 => by
    rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection] at h1
    let F : Finset Ord := {L, base, M, M + 1}
    have hF : ∀ x ∈ F, x < z := by
      intro x hx
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (hL_lt_M.trans (lt_add_one M)).trans hz
      · exact (hbase_lt_M.trans (lt_add_one M)).trans hz
      · exact (lt_add_one _).trans hz
      · exact hz
    obtain ⟨f, hmaps, hfix, hpres⟩ := h1.2 F hF
    have hL_in : L ∈ F := by simp [F]
    have hb_in : base ∈ F := by simp [F]
    have hM_in : M ∈ F := by simp [F]
    have hM1_in : M + 1 ∈ F := by simp [F]
    have hfM_lt : f M < M := hmaps M hM_in
    have hb_lt_fM : base < f M := by
      have := (hpres.2.1 base hb_in M hM_in).2 hbase_lt_M
      rwa [hfix base hb_in hbase_lt_M] at this
    have hfM_lt_fM1 : f M < f (M + 1) := (hpres.2.1 M hM_in (M + 1) hM1_in).2 (lt_add_one M)
    have h2_fM : rows 2 L (f M) := by
      have := (hpres.2.2.2 L hL_in M hM_in).2 ((RnWilken313.agree hR).2 ▸ hM_rowTwo)
      rwa [hfix L hL_in hL_lt_M, ← (RnWilken313.agree hR).2] at this
    have h1_fM : rows 1 (f M) (f (M + 1)) := by
      have := (hpres.2.2.1 M hM_in (M + 1) hM1_in).2 ((RnWilken313.agree hR).1 ▸ hM_succ)
      rwa [← (RnWilken313.agree hR).1] at this
    obtain ⟨m, hm⟩ := hcof_M (f M) hfM_lt
    let k := Nat.find (⟨m, hm⟩ : ∃ r, f M < top r)
    have hk_lt : f M < top k := Nat.find_spec (⟨m, hm⟩ : ∃ r, f M < top r)
    have hk_ge : base_m k ≤ f M := by
      cases hk_eq : k with
      | zero => rw [hbase0]; exact hb_lt_fM.le
      | succ k' =>
        rw [hbase_succ k']
        exact not_lt.1 (Nat.find_min (⟨m, hm⟩ : ∃ r, f M < top r) (by change k' < k; omega))
    rcases hk_ge.eq_or_lt with hEq | hLt
    · cases hk_eq : k with
      | zero => rw [hk_eq, hbase0] at hEq; exact absurd hEq hb_lt_fM.ne
      | succ k' =>
        rw [hk_eq, hbase_succ k'] at hEq
        rw [← hEq] at h1_fM hfM_lt_fM1
        exact hno1_top k' hfM_lt_fM1 h1_fM
    · exact hno_inner2 k (f M) hLt hk_lt h2_fM
  -- (f) No `<₂` from `L` to `M + 1` (since `L` is a limit ordinal and `M + 1` is a successor)
  have hnot_2_M1 : ¬ rows 2 L (M + 1) := by
    intro h2
    have h2w : Alexander313.Wilken.PureRelations.R2 L (M + 1) := (RnWilken313.agree hR).2 ▸ h2
    have hcof : ∀ w < L, ∃ Y : Finset Ord, (∀ y ∈ Y, w < y ∧ y < L) ∧
        ∃ hcard : (∅ ∪ Y).card = 1,
          ∀ i j : Fin 1,
            (False → Alexander313.Wilken.PureRelations.R1
              ((∅ ∪ Y).orderEmbOfFin hcard i) ((∅ ∪ Y).orderEmbOfFin hcard j)) ∧
            (False → Alexander313.Wilken.PureRelations.R2
              ((∅ ∪ Y).orderEmbOfFin hcard i) ((∅ ∪ Y).orderEmbOfFin hcard j)) := by
      intro w hw
      refine ⟨{w + 1}, fun y hy => ?_, by simp, fun _ _ => ⟨False.elim, False.elim⟩⟩
      rw [Finset.mem_singleton.1 hy]
      exact ⟨lt_add_one w, hL_lim w hw⟩
    obtain ⟨Y, hY, hcard, _⟩ :=
      RnSignedCovering313.cofinal h2w ∅ (fun _ h => absurd h (by simp)) 1
        (fun _ _ => False) (fun _ _ => False) hcof M (lt_add_one M)
    have hne : Y.Nonempty := Finset.card_pos.1 (by rw [← Finset.empty_union Y, hcard]; decide)
    obtain ⟨y, hy⟩ := hne
    exact ((hY y hy).1).not_ge (Order.lt_add_one_iff.1 (hY y hy).2)
  refine
    { not_rowOne_lt_M := hnot_lt_M
      M_rowTwo := hM_rowTwo
      M_unique := hM_uniq
      M_rowOne_succ := hM_succ
      M_no_rowOne_above := hM_no_above
      no_rowOne_above_M1 := fun {u z} hLu hu hz => by
        rcases lt_trichotomy u M with huM | rfl | hMu
        · exact hnot_lt_M hLu huM ((lt_add_one M).trans hz).le
        · exact hM_no_above hz
        · have heq : u = M + 1 := le_antisymm hu (Order.add_one_le_iff.2 hMu)
          rw [heq]; exact not_rows1_succ hR hz
      targets_le_M1 := fun {y} hLy hy => by
        rcases le_or_gt y base with hyb | hby
        · refine ⟨fun h2 => Or.inl ⟨hyb, h2⟩, ?_⟩
          rintro (⟨_, h2⟩ | ⟨m, rfl⟩ | rfl)
          · exact h2
          · exact absurd hyb ((hbase0 ▸ hbase_lt_top 0).trans_le (htop_mono.monotone (Nat.zero_le m))).not_ge
          · exact absurd hyb hbase_lt_M.not_ge
        · rcases lt_trichotomy y M with hyM | rfl | hMy
          · obtain ⟨m, hm⟩ := hcof_M y hyM
            let k := Nat.find (⟨m, hm⟩ : ∃ r, y < top r)
            have hk_lt : y < top k := Nat.find_spec (⟨m, hm⟩ : ∃ r, y < top r)
            have hk_ge : base_m k ≤ y := by
              cases hk_eq : k with
              | zero => rw [hbase0]; exact hby.le
              | succ k' =>
                rw [hbase_succ k']
                exact not_lt.1 (Nat.find_min (⟨m, hm⟩ : ∃ r, y < top r) (by change k' < k; omega))
            rcases hk_ge.eq_or_lt with hEq | hLt
            · cases hk_eq : k with
              | zero => rw [hk_eq, hbase0] at hEq; exact absurd hEq hby.ne
              | succ k' =>
                rw [hk_eq, hbase_succ k'] at hEq; subst hEq
                exact iff_of_true (hrowTwo k') (Or.inr (Or.inl ⟨k', rfl⟩))
            · refine iff_of_false (hno_inner2 k y hLt hk_lt) ?_
              rintro (⟨hyb', _⟩ | ⟨r, rfl⟩ | rfl)
              · exact hby.not_ge hyb'
              · rcases lt_or_ge r k with hrk | hkr
                · have hle : top r ≤ base_m k := by
                    cases hk_eq : k with
                    | zero => rw [hk_eq] at hrk; exact absurd hrk (Nat.not_lt_zero _)
                    | succ k' =>
                      rw [hk_eq] at hrk
                      rw [hbase_succ k']; exact htop_mono.monotone (Nat.lt_succ_iff.1 hrk)
                  exact hLt.not_ge hle
                · exact hk_lt.not_ge (htop_mono.monotone hkr)
              · exact lt_irrefl _ hyM
          · exact iff_of_true hM_rowTwo (Or.inr (Or.inr rfl))
          · have heq : y = M + 1 := le_antisymm hy (Order.add_one_le_iff.2 hMy)
            subst heq
            refine iff_of_false hnot_2_M1 ?_
            rintro (⟨hyb', _⟩ | ⟨r, hr⟩ | hEq)
            · exact (hbase_lt_M.trans (lt_add_one M)).not_ge hyb'
            · exact ((htop_lt_M r).trans (lt_add_one M)).ne' hr
            · exact (lt_add_one M).ne' hEq }

/-- A `P3ChainFork rows k n u` asserts `k` strictly increasing `P₃` pairs `(m_i, s_i)` from `u`
(`u < m_0 < s_0 < m_1 < s_1 < ... < m_{k-1} < s_{k-1}`, `u <₂ m_i`, `m_i <₁ s_i`) followed by
`n` strictly increasing `<₂`-targets `g_r` of `u` strictly above all `s_i`. -/
def P3ChainFork (rows : Rows) (k n : ℕ) (u : Ord) : Prop :=
  ∃ m s : Fin k → Ord,
    (∀ i : Fin k, u < m i ∧ m i < s i ∧ rows 2 u (m i) ∧ rows 1 (m i) (s i)) ∧
    (∀ i j : Fin k, i < j → s i < m j) ∧
    ∃ g : Fin n → Ord, StrictMono g ∧
      ∀ r : Fin n, u < g r ∧ (∀ i : Fin k, s i < g r) ∧ rows 2 u (g r)

theorem P3ChainFork.mono_n {k n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {u : Ord}
    (h : P3ChainFork rows k n₂ u) : P3ChainFork rows k n₁ u := by
  rcases h with ⟨m, s, hms, hord, g, hg_mono, hg⟩
  exact ⟨m, s, hms, hord, fun r => g ⟨r.1, r.2.trans_le hn⟩,
    fun r₁ r₂ hr => hg_mono hr, fun r => hg ⟨r.1, r.2.trans_le hn⟩⟩

theorem P3ChainFork.mono_k {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) {u : Ord}
    (h : P3ChainFork rows k₂ n u) : P3ChainFork rows k₁ 0 u := by
  rcases h with ⟨m, s, hms, hord, _⟩
  exact ⟨fun i => m ⟨i.1, i.2.trans_le hk⟩, fun i => s ⟨i.1, i.2.trans_le hk⟩,
    fun i => hms ⟨i.1, i.2.trans_le hk⟩, fun i j hij => hord ⟨i.1, i.2.trans_le hk⟩ ⟨j.1, j.2.trans_le hk⟩ hij,
    Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- Reflection of `P3ChainFork rows k n L` below `L` when `rows 2 L z`, `rows 1 L z`, and all
witnesses lie strictly below `z`. -/
private theorem reflect_p3ChainFork (hR : presents (· ≤ 2) false rows)
    {L z : Ord} {k n : ℕ} (h2 : rows 2 L z) (h1L : rows 1 L z)
    (m s : Fin k → Ord) (g : Fin n → Ord)
    (hms : ∀ i : Fin k, L < m i ∧ m i < s i ∧ rows 2 L (m i) ∧ rows 1 (m i) (s i))
    (hord : ∀ i j : Fin k, i < j → s i < m j)
    (hg_mono : StrictMono g)
    (hg : ∀ r : Fin n, L < g r ∧ (∀ i : Fin k, s i < g r) ∧ rows 2 L (g r))
    (hL_lt : L < z) (hs_lt : ∀ i : Fin k, s i < z) (hg_lt : ∀ r : Fin n, g r < z) :
    ∃ u < L, rows 1 u L ∧ P3ChainFork rows k n u := by
  have h2w : Alexander313.Wilken.PureRelations.R2 L z := (RnWilken313.agree hR).2 ▸ h2
  let F : Finset Ord :=
    insert L ((Finset.univ.image m ∪ Finset.univ.image s) ∪ Finset.univ.image g)
  have hL_in : L ∈ F := Finset.mem_insert_self _ _
  have hm_in : ∀ i, m i ∈ F := fun i => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem m (Finset.mem_univ i))))
  have hs_in : ∀ i, s i ∈ F := fun i => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem s (Finset.mem_univ i))))
  have hg_in : ∀ r, g r ∈ F := fun r => Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ r)))
  have hF : ∀ x ∈ F, x < z := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx1
    · exact hL_lt
    · rcases Finset.mem_union.1 hx1 with hx2 | hxg
      · rcases Finset.mem_union.1 hx2 with hxm | hxs
        · rcases Finset.mem_image.1 hxm with ⟨i, -, rfl⟩; exact (hms i).2.1.trans (hs_lt i)
        · rcases Finset.mem_image.1 hxs with ⟨i, -, rfl⟩; exact hs_lt i
      · rcases Finset.mem_image.1 hxg with ⟨r, -, rfl⟩; exact hg_lt r
  obtain ⟨f, hf_cov, hf_link⟩ := RnSignedCovering313.linked h2w F hF
  refine ⟨f L, hf_cov.1 L hL_in, ?_, fun i => f (m i), fun i => f (s i), ?_, ?_,
    fun r => f (g r), ?_, ?_⟩
  · rw [(RnWilken313.agree hR).1]
    exact hf_link L hL_in le_rfl ((RnWilken313.agree hR).1 ▸ h1L)
  · intro i
    refine ⟨hf_cov.2.2.1 L hL_in (m i) (hm_in i) (hms i).1,
      hf_cov.2.2.1 (m i) (hm_in i) (s i) (hs_in i) (hms i).2.1, ?_, ?_⟩
    · rw [(RnWilken313.agree hR).2]
      exact hf_cov.2.2.2.2 L hL_in (m i) (hm_in i) ((RnWilken313.agree hR).2 ▸ (hms i).2.2.1)
    · rw [(RnWilken313.agree hR).1]
      exact hf_cov.2.2.2.1 (m i) (hm_in i) (s i) (hs_in i) ((RnWilken313.agree hR).1 ▸ (hms i).2.2.2)
  · intro i j hij
    exact hf_cov.2.2.1 (s i) (hs_in i) (m j) (hm_in j) (hord i j hij)
  · intro r₁ r₂ hr
    exact hf_cov.2.2.1 (g r₁) (hg_in r₁) (g r₂) (hg_in r₂) (hg_mono hr)
  · intro r
    refine ⟨hf_cov.2.2.1 L hL_in (g r) (hg_in r) (hg r).1,
      fun i => hf_cov.2.2.1 (s i) (hs_in i) (g r) (hg_in r) ((hg r).2.1 i), ?_⟩
    rw [(RnWilken313.agree hR).2]
    exact hf_cov.2.2.2.2 L hL_in (g r) (hg_in r) ((RnWilken313.agree hR).2 ▸ (hg r).2.2)

/-- Boundary reflection of `P3ChainFork rows (k + 1) 0 L` when the last `s_k = z` (i.e. `rows 1 (m k) z`). -/
private theorem reflect_p3Chain_at_top (hR : presents (· ≤ 2) false rows)
    {L z : Ord} {k : ℕ} (h2 : rows 2 L z) (h1L : rows 1 L z)
    (m : Fin (k + 1) → Ord) (s : Fin k → Ord)
    (hm_lt : ∀ i : Fin (k + 1), L < m i ∧ m i < z ∧ rows 2 L (m i))
    (hs : ∀ i : Fin k, m i.castSucc < s i ∧ rows 1 (m i.castSucc) (s i) ∧ s i < m i.succ)
    (hlast : rows 1 (m (Fin.last k)) z) :
    ∃ u < L, rows 1 u L ∧ P3ChainFork rows (k + 1) 0 u := by
  have h2w : Alexander313.Wilken.PureRelations.R2 L z := (RnWilken313.agree hR).2 ▸ h2
  let F : Finset Ord := insert L (Finset.univ.image m ∪ Finset.univ.image s)
  have hL_in : L ∈ F := Finset.mem_insert_self _ _
  have hm_in : ∀ i, m i ∈ F := fun i => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem m (Finset.mem_univ i)))
  have hs_in : ∀ i, s i ∈ F := fun i => Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem s (Finset.mem_univ i)))
  have hF : ∀ x ∈ F, x < z := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx1
    · exact (hm_lt (Fin.last k)).1.trans (hm_lt (Fin.last k)).2.1
    · rcases Finset.mem_union.1 hx1 with hxm | hxs
      · rcases Finset.mem_image.1 hxm with ⟨i, -, rfl⟩; exact (hm_lt i).2.1
      · rcases Finset.mem_image.1 hxs with ⟨i, -, rfl⟩; exact (hs i).2.2.trans (hm_lt i.succ).2.1
  obtain ⟨f, hf_cov, hf_link⟩ := RnSignedCovering313.linked h2w F hF
  let s' : Fin (k + 1) → Ord := fun i => if h : i.1 < k then f (s ⟨i.1, h⟩) else L
  have hm_mono : StrictMono m := by
    have hstep : ∀ i : Fin k, m i.castSucc < m i.succ := fun i => (hs i).1.trans (hs i).2.2
    intro i j hij
    induction j using Fin.inductionOn with
    | zero => exact absurd hij (Fin.not_lt_zero _)
    | succ j' ih =>
      rcases (Nat.lt_succ_iff.1 hij).lt_or_eq with hlt | hEq
      · exact (ih hlt).trans (hstep j')
      · rw [show i = j'.castSucc from Fin.ext hEq]; exact hstep j'
  refine ⟨f L, hf_cov.1 L hL_in, ?_, fun i => f (m i), s', ?_, ?_,
    Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · rw [(RnWilken313.agree hR).1]
    exact hf_link L hL_in le_rfl ((RnWilken313.agree hR).1 ▸ h1L)
  · intro i
    refine ⟨hf_cov.2.2.1 L hL_in (m i) (hm_in i) (hm_lt i).1, ?_, ?_, ?_⟩
    · dsimp only [s']
      split_ifs with hi
      · exact hf_cov.2.2.1 (m i) (hm_in i) (s ⟨i.1, hi⟩) (hs_in _) (hs ⟨i.1, hi⟩).1
      · exact hf_cov.1 (m i) (hm_in i)
    · rw [(RnWilken313.agree hR).2]
      exact hf_cov.2.2.2.2 L hL_in (m i) (hm_in i) ((RnWilken313.agree hR).2 ▸ (hm_lt i).2.2)
    · dsimp only [s']
      split_ifs with hi
      · rw [(RnWilken313.agree hR).1]
        exact hf_cov.2.2.2.1 (m i) (hm_in i) (s ⟨i.1, hi⟩) (hs_in _)
          ((RnWilken313.agree hR).1 ▸ (hs ⟨i.1, hi⟩).2.1)
      · have hi_eq : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
        subst hi_eq
        rw [(RnWilken313.agree hR).1]
        exact hf_link (m (Fin.last k)) (hm_in _) (hm_lt _).1.le ((RnWilken313.agree hR).1 ▸ hlast)
  · intro i j hij
    have hi : i.1 < k := lt_of_lt_of_le hij (Nat.le_of_lt_succ j.2)
    dsimp only [s']
    rw [dif_pos hi]
    have hlt_orig : s ⟨i.1, hi⟩ < m j := by
      have h1 : s ⟨i.1, hi⟩ < m (⟨i.1, hi⟩ : Fin k).succ := (hs ⟨i.1, hi⟩).2.2
      have hle : (⟨i.1, hi⟩ : Fin k).succ ≤ j := by
        change i.1 + 1 ≤ j.1; exact hij
      exact h1.trans_le (hm_mono.monotone hle)
    exact hf_cov.2.2.1 (s ⟨i.1, hi⟩) (hs_in _) (m j) (hm_in j) hlt_orig

/-! ### 2. Canonical Block Profiles, Prefix Isomorphism, and `ShiftWall` Multiplication Transfer -/

private noncomputable def offB (i m : ℕ) : Ord :=
  coreBound * (ω * (i : Ord) + ((m + 1 : ℕ) : Ord))

private noncomputable def offM (i : ℕ) : Ord :=
  coreBound * (ω * ((i + 1 : ℕ) : Ord))

private noncomputable def offBase : ℕ → ℕ → Ord
  | 0, 0 => 0
  | i + 1, 0 => offM i + 1
  | i, m + 1 => offB i m

private theorem offBase_add_coreBound (i m : ℕ) : offBase i m + coreBound = offB i m := by
  cases m with
  | zero =>
    cases i with
    | zero => simp [offBase, offB]
    | succ i' =>
      simp only [offBase, offM, offB]
      rw [add_assoc, one_add_coreBound, ← mul_add_one]
      push_cast; rfl
  | succ m' =>
    simp only [offBase, offB]
    rw [← mul_add_one, add_assoc]; push_cast; rfl

private theorem offBase_lt_offB (i m : ℕ) : offBase i m < offB i m := by
  rw [← offBase_add_coreBound]; exact lt_add_of_pos_right _ coreBound_pos

private theorem offB_strictMono_m (i : ℕ) : StrictMono (offB i) := fun _ _ h => by
  simp only [offB]
  exact mul_lt_mul_of_pos_left ((add_lt_add_iff_left _).2 (Nat.cast_lt.2 (Nat.succ_lt_succ h))) coreBound_pos

private theorem offB_lt_offM (i m : ℕ) : offB i m < offM i := by
  simp only [offB, offM]
  apply mul_lt_mul_of_pos_left _ coreBound_pos
  rw [show ((i + 1 : ℕ) : Ord) = (i : Ord) + 1 by push_cast; rfl, mul_add_one]
  exact (add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 (m + 1))

private theorem offM_strictMono : StrictMono offM := fun _ _ h => by
  simp only [offM]
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (Nat.cast_lt.2 (Nat.succ_lt_succ h)) omega0_pos) coreBound_pos

private theorem offM_add_one_le_offBase_succ (i m : ℕ) : offM i + 1 ≤ offBase (i + 1) m := by
  cases m with
  | zero => exact le_rfl
  | succ m' =>
    simp only [offBase]
    have hlt : offM i + 1 < offB (i + 1) m' := by
      have h0 : offBase (i + 1) 0 = offM i + 1 := rfl
      rw [← h0]
      exact (offBase_lt_offB (i + 1) 0).trans_le ((offB_strictMono_m (i + 1)).monotone (Nat.zero_le m'))
    exact hlt.le

private theorem offB_pos (i m : ℕ) : (0 : Ord) < offB i m := by
  simp only [offB]
  exact mul_pos coreBound_pos (lt_of_le_of_lt zero_le
    (lt_add_of_pos_right _ (by exact_mod_cast Nat.succ_pos m)))

private theorem offM_pos (i : ℕ) : (0 : Ord) < offM i :=
  (offB_pos i 0).trans (offB_lt_offM i 0)

private theorem exists_offB_gt_of_lt_offM (i : ℕ) {x : Ord} (hx : x < offM i) :
    ∃ q : ℕ, x < offB i q := by
  have hL : L2 0 0 + x < M2 0 0 i := (add_lt_add_iff_left (L2 0 0)).2 hx
  obtain ⟨q, hq⟩ := exists_B2_gt_of_lt_M2 0 0 i hL
  exact ⟨q, (add_lt_add_iff_left (L2 0 0)).1 hq⟩

private theorem offM_limit (i : ℕ) : ∀ w < offM i, w + 1 < offM i := by
  intro w hw
  obtain ⟨q, hq⟩ := exists_offB_gt_of_lt_offM i hw
  have h1 : w + 1 ≤ offB i q := Order.add_one_le_iff.2 hq
  exact h1.trans_lt (offB_lt_offM i q)

private theorem add_offM_limit (L : Ord) (i : ℕ) : ∀ w < L + offM i, w + 1 < L + offM i := by
  intro w hw
  rcases lt_or_ge w L with hwL | hLw
  · exact (Order.add_one_le_iff.2 hwL).trans_lt (lt_add_of_pos_right L (offM_pos i))
  · have hsub : w - L < offM i := (add_lt_add_iff_left L).1 (by rwa [Ordinal.add_sub_cancel_of_le hLw])
    have hlt := offM_limit i (w - L) hsub
    have heq : w + 1 = L + ((w - L) + 1) := by rw [← add_assoc, Ordinal.add_sub_cancel_of_le hLw]
    rw [heq]; exact (add_lt_add_iff_left L).2 hlt

private theorem L2_add_offB (k n i m : ℕ) : L2 k n + offB i m = B2 k n i m := rfl
private theorem L2_add_offM (k n i : ℕ) : L2 k n + offM i = M2 k n i := rfl

private theorem L2_add_offBase (k n i m : ℕ) : L2 k n + offBase i m = Bbase2 k n i m := by
  cases m with
  | zero =>
    cases i with
    | zero => simp [offBase, Bbase2]
    | succ i' => simp [offBase, Bbase2, offM, M2, add_assoc]
  | succ m' => simp [offBase, Bbase2, offB, B2]

private theorem L2_add_offBase_post (k n j : ℕ) : L2 k n + offBase (k + 1) j = P2 k n j := by
  cases j with
  | zero => simp [offBase, offM, M2, P2, add_assoc]
  | succ j' => rfl

private theorem T_sub_L_eq_offBase (m : ℕ) : T m - L m = offBase 0 m := by
  rw [T_eq_L_add m, Ordinal.add_sub_cancel]
  cases m with
  | zero => simp [offBase]
  | succ m' => simp [offBase, offB]

private theorem T2_sub_L2_eq_offBase (r m : ℕ) : T2 r m - L2 r m = offBase (r + 1) m := by
  rw [T2, ← L2_add_offBase_post r m m, Ordinal.add_sub_cancel]

private theorem classify_lt_offB (r m : ℕ) {α : Ord} (hα : α < offB r m) :
    α = 0 ∨
    (∃ i : Fin r, α = offM i.1) ∨
    (∃ i : Fin r, α = offM i.1 + 1) ∨
    (∃ i : Fin r, ∃ q : ℕ, α = offB i.1 q) ∨
    (∃ q : Fin m, α = offB r q.1) ∨
    (∃ i : Fin r, ∃ q : ℕ, offBase i.1 q < α ∧ α < offB i.1 q) ∨
    (∃ q : Fin (m + 1), offBase r q.1 < α ∧ α < offB r q.1) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ α) with rfl | hα0
  · exact Or.inl rfl
  · by_cases hex : ∃ i : ℕ, i < r ∧ α ≤ offM i + 1
    · classical
      let i := Nat.find hex
      have hi_spec : i < r ∧ α ≤ offM i + 1 := Nat.find_spec hex
      have hi_lt : i < r := hi_spec.1
      have hα_le : α ≤ offM i + 1 := hi_spec.2
      rcases hα_le.eq_or_lt with hEq1 | hLt1
      · exact Or.inr (Or.inr (Or.inl ⟨⟨i, hi_lt⟩, hEq1⟩))
      · have hα_leM : α ≤ offM i := Order.lt_add_one_iff.1 hLt1
        rcases hα_leM.eq_or_lt with hEqM | hLtM
        · exact Or.inr (Or.inl ⟨⟨i, hi_lt⟩, hEqM⟩)
        · have hbase0_lt : offBase i 0 < α := by
            cases hi_eq : i with
            | zero => simpa [offBase] using hα0
            | succ i' =>
              simp only [offBase]
              have hnot := Nat.find_min hex (by change i' < i; omega)
              push Not at hnot
              exact hnot (Nat.lt_trans (by omega) hi_lt)
          obtain ⟨q0, hq0⟩ := exists_offB_gt_of_lt_offM i hLtM
          let q := Nat.find (⟨q0, hq0.le⟩ : ∃ q, α ≤ offB i q)
          have hq_le : α ≤ offB i q := Nat.find_spec (⟨q0, hq0.le⟩ : ∃ q, α ≤ offB i q)
          rcases hq_le.eq_or_lt with hEqB | hLtB
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, hi_lt⟩, q, hEqB⟩)))
          · have hbase_lt : offBase i q < α := by
              cases hq_eq : q with
              | zero => exact hbase0_lt
              | succ q' =>
                simp only [offBase]
                exact not_le.1 (Nat.find_min (⟨q0, hq0.le⟩ : ∃ q, α ≤ offB i q) (by change q' < q; omega))
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, hi_lt⟩, q, hbase_lt, hLtB⟩)))))
    · push Not at hex
      have hbase0_lt : offBase r 0 < α := by
        cases r with
        | zero => simpa [offBase] using hα0
        | succ r' => exact hex r' (Nat.lt_succ_self r')
      classical
      let q := Nat.find (⟨m, hα.le⟩ : ∃ q, α ≤ offB r q)
      have hq_le : α ≤ offB r q := Nat.find_spec (⟨m, hα.le⟩ : ∃ q, α ≤ offB r q)
      have hq_le_m : q ≤ m := Nat.find_min' (⟨m, hα.le⟩ : ∃ q, α ≤ offB r q) hα.le
      rcases hq_le.eq_or_lt with hEqB | hLtB
      · have hq_lt_m : q < m := by
          by_contra hge
          have hqe : q = m := le_antisymm hq_le_m (not_lt.1 hge)
          rw [hqe] at hEqB
          exact hα.ne hEqB
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨q, hq_lt_m⟩, hEqB⟩))))
      · have hbase_lt : offBase r q < α := by
          cases hq_eq : q with
          | zero => exact hbase0_lt
          | succ q' =>
            simp only [offBase]
            exact not_le.1 (Nat.find_min (⟨m, hα.le⟩ : ∃ q, α ≤ offB r q) (by change q' < q; omega))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨q, Nat.lt_succ_of_le hq_le_m⟩, hbase_lt, hLtB⟩)))))

/-- No limit ordinal has a `<₂`-edge to any successor ordinal `b + 1`. -/
private theorem not_rowTwo_succ_of_limit (hR : presents (· ≤ 2) false rows) {a b : Ord}
    (ha : ∀ w < a, w + 1 < a) : ¬ rows 2 a (b + 1) := by
  intro h2
  have h2w : Alexander313.Wilken.PureRelations.R2 a (b + 1) := (RnWilken313.agree hR).2 ▸ h2
  have hcof : ∀ w < a, ∃ Y : Finset Ord, (∀ y ∈ Y, w < y ∧ y < a) ∧
      ∃ hcard : (∅ ∪ Y).card = 1,
        ∀ i j : Fin 1,
          (False → Alexander313.Wilken.PureRelations.R1
            ((∅ ∪ Y).orderEmbOfFin hcard i) ((∅ ∪ Y).orderEmbOfFin hcard j)) ∧
          (False → Alexander313.Wilken.PureRelations.R2
            ((∅ ∪ Y).orderEmbOfFin hcard i) ((∅ ∪ Y).orderEmbOfFin hcard j)) := by
    intro w hw
    refine ⟨{w + 1}, fun y hy => ?_, by simp, fun _ _ => ⟨False.elim, False.elim⟩⟩
    rw [Finset.mem_singleton.1 hy]
    exact ⟨lt_add_one w, ha w hw⟩
  obtain ⟨Y, hY, hcard, _⟩ :=
    RnSignedCovering313.cofinal h2w ∅ (fun _ h => absurd h (by simp)) 1
      (fun _ _ => False) (fun _ _ => False) hcof b (lt_add_one b)
  have hne : Y.Nonempty := Finset.card_pos.1 (by rw [← Finset.empty_union Y, hcard]; decide)
  obtain ⟨y, hy⟩ := hne
  exact ((hY y hy).1).not_ge (Order.lt_add_one_iff.1 (hY y hy).2)

/-- Uniform block profile on `[L, L + offB r m)` with `r` completed `ω`-blocks and `m`
completed trailing core blocks plus one open trailing core block. -/
private structure BlockProfile (rows : Rows) (L : Ord) (r m : ℕ) : Prop where
  L_rowOne : ∀ {y : Ord}, L ≤ y → rows 1 L y
  B_rowTwo : ∀ (i : Fin r) (q : ℕ), rows 2 L (L + offB i.1 q)
  B_no1 : ∀ (i : Fin r) (q : ℕ) {z : Ord}, L + offB i.1 q < z → ¬ rows 1 (L + offB i.1 q) z
  B_shift : ∀ (i : Fin r) (q : ℕ) {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
    (rows 1 (L + offBase i.1 q + a) (L + offBase i.1 q + b) ↔ rows 1 a b) ∧
    (rows 2 (L + offBase i.1 q + a) (L + offBase i.1 q + b) ↔ rows 2 a b)
  M_rowTwo : ∀ (i : Fin r), rows 2 L (L + offM i.1)
  M_succ : ∀ (i : Fin r), rows 1 (L + offM i.1) (L + offM i.1 + 1)
  M_no1_above : ∀ (i : Fin r) {z : Ord}, L + offM i.1 + 1 < z → ¬ rows 1 (L + offM i.1) z
  tail_rowTwo : ∀ (q : Fin m), rows 2 L (L + offB r q.1)
  tail_no1 : ∀ (q : Fin m) {z : Ord}, L + offB r q.1 < z → ¬ rows 1 (L + offB r q.1) z
  tail_shift : ∀ (q : Fin (m + 1)) {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
    (rows 1 (L + offBase r q.1 + a) (L + offBase r q.1 + b) ↔ rows 1 a b) ∧
    (rows 2 (L + offBase r q.1 + a) (L + offBase r q.1 + b) ↔ rows 2 a b)
  no_inner2 : ∀ {α : Ord}, 0 < α → α < offB r m → rows 2 L (L + α) →
    (∃ i : Fin r, ∃ q : ℕ, α = offB i.1 q) ∨
    (∃ i : Fin r, α = offM i.1) ∨
    (∃ q : Fin m, α = offB r q.1)

/-- Any two ordinals `L, L'` sharing a `BlockProfile rows · r m` are `(<₁, <₂)`-isomorphic
on `[L, L + offB r m) ≃ [L', L' + offB r m)`. -/
private theorem prefix_iso_of_profile (hR : presents (· ≤ 2) false rows)
    {L L' : Ord} {r m : ℕ}
    (hL : BlockProfile rows L r m) (hL' : BlockProfile rows L' r m)
    {α β : Ord} (hαβ : α < β) (hβ : β < offB r m) :
    (rows 1 (L + α) (L + β) ↔ rows 1 (L' + α) (L' + β)) ∧
    (rows 2 (L + α) (L + β) ↔ rows 2 (L' + α) (L' + β)) := by
  have hα : α < offB r m := hαβ.trans hβ
  have hinner : ∀ (i q : ℕ), offBase i q < α → α < offB i q →
      (∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
        (rows 1 (L + offBase i q + a) (L + offBase i q + b) ↔ rows 1 a b) ∧
        (rows 2 (L + offBase i q + a) (L + offBase i q + b) ↔ rows 2 a b)) →
      (∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
        (rows 1 (L' + offBase i q + a) (L' + offBase i q + b) ↔ rows 1 a b) ∧
        (rows 2 (L' + offBase i q + a) (L' + offBase i q + b) ↔ rows 2 a b)) →
      (rows 1 (L + α) (L + β) ↔ rows 1 (L' + α) (L' + β)) ∧
      (rows 2 (L + α) (L + β) ↔ rows 2 (L' + α) (L' + β)) := by
    intro i q hlo hhi hshL hshL'
    rcases lt_or_ge β (offB i q) with hβhi | hβge
    · let a := α - offBase i q
      let b := β - offBase i q
      have ha_eq : offBase i q + a = α := Ordinal.add_sub_cancel_of_le hlo.le
      have hb_eq : offBase i q + b = β := Ordinal.add_sub_cancel_of_le (hlo.trans hαβ).le
      have ha0 : 0 < a := (add_lt_add_iff_left (offBase i q)).1 (by rw [add_zero, ha_eq]; exact hlo)
      have hab : a ≤ b := (add_le_add_iff_left (offBase i q)).1 (by rw [ha_eq, hb_eq]; exact hαβ.le)
      have hb_lt : b < coreBound := (add_lt_add_iff_left (offBase i q)).1
        (by rw [hb_eq, offBase_add_coreBound]; exact hβhi)
      have h1 := hshL ha0 hab hb_lt
      have h2 := hshL' ha0 hab hb_lt
      rw [add_assoc, ha_eq, add_assoc, hb_eq] at h1 h2
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    · have hnoL : ¬ rows 1 (L + α) (L + β) := by
        apply no_rowOne_from_interior_core hR (base := L + offBase i q)
        · exact (add_lt_add_iff_left L).2 hlo
        · rw [add_assoc, offBase_add_coreBound]; exact (add_lt_add_iff_left L).2 hhi
        · rw [add_assoc, offBase_add_coreBound]; exact (add_le_add_iff_left L).2 hβge
        · exact fun ha hab hb => hshL ha hab hb
      have hnoL' : ¬ rows 1 (L' + α) (L' + β) := by
        apply no_rowOne_from_interior_core hR (base := L' + offBase i q)
        · exact (add_lt_add_iff_left L').2 hlo
        · rw [add_assoc, offBase_add_coreBound]; exact (add_lt_add_iff_left L').2 hhi
        · rw [add_assoc, offBase_add_coreBound]; exact (add_le_add_iff_left L').2 hβge
        · exact fun ha hab hb => hshL' ha hab hb
      exact ⟨iff_of_false hnoL hnoL',
        iff_of_false (fun h => hnoL (rows2_rows1 hR h)) (fun h => hnoL' (rows2_rows1 hR h))⟩
  rcases classify_lt_offB r m hα with
    rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, q, rfl⟩ | ⟨q, rfl⟩ | ⟨i, q, hlo, hhi⟩ | ⟨q, hlo, hhi⟩
  · rw [add_zero, add_zero]
    refine ⟨iff_of_true (hL.L_rowOne le_self_add) (hL'.L_rowOne le_self_add), ?_⟩
    constructor
    · intro h2
      rcases hL.no_inner2 hαβ hβ h2 with ⟨i, q, rfl⟩ | ⟨i, rfl⟩ | ⟨q, rfl⟩
      · exact hL'.B_rowTwo i q
      · exact hL'.M_rowTwo i
      · exact hL'.tail_rowTwo q
    · intro h2
      rcases hL'.no_inner2 hαβ hβ h2 with ⟨i, q, rfl⟩ | ⟨i, rfl⟩ | ⟨q, rfl⟩
      · exact hL.B_rowTwo i q
      · exact hL.M_rowTwo i
      · exact hL.tail_rowTwo q
  · have hβ_ge : offM i.1 + 1 ≤ β := Order.add_one_le_iff.2 hαβ
    rcases hβ_ge.eq_or_lt with hEq | hGt
    · rw [← hEq, ← add_assoc, ← add_assoc]
      refine ⟨iff_of_true (hL.M_succ i) (hL'.M_succ i),
        iff_of_false (not_rowTwo_succ_of_limit hR (add_offM_limit L i.1))
          (not_rowTwo_succ_of_limit hR (add_offM_limit L' i.1))⟩
    · have hnoL : ¬ rows 1 (L + offM i.1) (L + β) :=
        hL.M_no1_above i (by rw [add_assoc]; exact (add_lt_add_iff_left L).2 hGt)
      have hnoL' : ¬ rows 1 (L' + offM i.1) (L' + β) :=
        hL'.M_no1_above i (by rw [add_assoc]; exact (add_lt_add_iff_left L').2 hGt)
      exact ⟨iff_of_false hnoL hnoL',
        iff_of_false (fun h => hnoL (rows2_rows1 hR h)) (fun h => hnoL' (rows2_rows1 hR h))⟩
  · have hnoL : ¬ rows 1 (L + (offM i.1 + 1)) (L + β) := by
      rw [← add_assoc]; exact not_rows1_succ hR (by rw [add_assoc]; exact (add_lt_add_iff_left L).2 hαβ)
    have hnoL' : ¬ rows 1 (L' + (offM i.1 + 1)) (L' + β) := by
      rw [← add_assoc]; exact not_rows1_succ hR (by rw [add_assoc]; exact (add_lt_add_iff_left L').2 hαβ)
    exact ⟨iff_of_false hnoL hnoL',
      iff_of_false (fun h => hnoL (rows2_rows1 hR h)) (fun h => hnoL' (rows2_rows1 hR h))⟩
  · have hnoL := hL.B_no1 i q ((add_lt_add_iff_left L).2 hαβ)
    have hnoL' := hL'.B_no1 i q ((add_lt_add_iff_left L').2 hαβ)
    exact ⟨iff_of_false hnoL hnoL',
      iff_of_false (fun h => hnoL (rows2_rows1 hR h)) (fun h => hnoL' (rows2_rows1 hR h))⟩
  · have hnoL := hL.tail_no1 q ((add_lt_add_iff_left L).2 hαβ)
    have hnoL' := hL'.tail_no1 q ((add_lt_add_iff_left L').2 hαβ)
    exact ⟨iff_of_false hnoL hnoL',
      iff_of_false (fun h => hnoL (rows2_rows1 hR h)) (fun h => hnoL' (rows2_rows1 hR h))⟩
  · exact hinner i.1 q hlo hhi (fun ha hab hb => hL.B_shift i q ha hab hb)
      (fun ha hab hb => hL'.B_shift i q ha hab hb)
  · exact hinner r q.1 hlo hhi (fun ha hab hb => hL.tail_shift q ha hab hb)
      (fun ha hab hb => hL'.tail_shift q ha hab hb)

/-- Transfer `¬ P3ChainFork rows p q u` across `X * ω` for any `ShiftWall rows X`. -/
private theorem no_p3ChainFork_lt_mul_omega (hR : presents (· ≤ 2) false rows)
    {X : Ord} (hX : ShiftWall rows X) {p q : ℕ}
    (hno : ∀ {u : Ord}, u ≤ X → (∀ {z : Ord}, u ≤ z → rows 1 u z) → ¬ P3ChainFork rows p q u)
    {u : Ord} (hu : u < X * ω) (h1 : ∀ {z : Ord}, u ≤ z → rows 1 u z) :
    ¬ P3ChainFork rows p q u := by
  obtain ⟨r0, hr0⟩ := exists_mul_nat_lt_of_lt_mul_omega hu
  have hex : ∃ r : ℕ, u ≤ X * ((r + 1 : ℕ) : Ord) :=
    ⟨r0, hr0.le.trans (mul_le_mul_right (Nat.cast_le.2 (Nat.le_succ r0)) X)⟩
  classical
  let r := Nat.find hex
  have hr_le : u ≤ X * ((r + 1 : ℕ) : Ord) := Nat.find_spec hex
  cases hr_eq : r with
  | zero =>
    rw [hr_eq] at hr_le
    have huX : u ≤ X := by simpa using hr_le
    exact hno huX h1
  | succ r' =>
    have hgt : X * ((r' + 1 : ℕ) : Ord) < u :=
      not_le.1 (Nat.find_min hex (by change r' < r; omega))
    let B := X * ((r' + 1 : ℕ) : Ord)
    let u' := u - B
    have hu_eq : B + u' = u := Ordinal.add_sub_cancel_of_le hgt.le
    have hu'_pos : 0 < u' := (add_lt_add_iff_left B).1 (by rw [add_zero, hu_eq]; exact hgt)
    have hu'_le : u' ≤ X := (add_le_add_iff_left B).1 (by
      rw [hu_eq]
      have hB : B + X = X * (((r' + 1) + 1 : ℕ) : Ord) := by
        simp only [B, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [hB, ← hr_eq]; exact hr_le)
    have h1' : ∀ {z' : Ord}, u' ≤ z' → rows 1 u' z' := fun {z'} hz' => by
      have hsh := hX.mul_nat_shift hR (r' + 1) hu'_pos hz'
      exact hsh.1.1 (by rw [hu_eq]; exact h1 (by rw [← hu_eq]; exact (add_le_add_iff_left B).2 hz'))
    intro hfork
    rcases hfork with ⟨m, s, hms, hord, g, hg_mono, hg⟩
    refine hno hu'_le h1' ⟨fun i => m i - B, fun i => s i - B, ?_, ?_, fun j => g j - B, ?_, ?_⟩
    · intro i
      have hm_gt : B < m i := hgt.trans (hms i).1
      have hs_gt : B < s i := hm_gt.trans (hms i).2.1
      have hm_eq : B + (m i - B) = m i := Ordinal.add_sub_cancel_of_le hm_gt.le
      have hs_eq : B + (s i - B) = s i := Ordinal.add_sub_cancel_of_le hs_gt.le
      have hu'm : u' < m i - B := (add_lt_add_iff_left B).1 (by rw [hu_eq, hm_eq]; exact (hms i).1)
      have hms' : m i - B < s i - B := (add_lt_add_iff_left B).1 (by rw [hm_eq, hs_eq]; exact (hms i).2.1)
      refine ⟨hu'm, hms',
        (hX.mul_nat_shift hR (r' + 1) hu'_pos hu'm.le).2.1 (by rw [hu_eq, hm_eq]; exact (hms i).2.2.1),
        (hX.mul_nat_shift hR (r' + 1) (hu'_pos.trans hu'm) hms'.le).1.1 (by rw [hm_eq, hs_eq]; exact (hms i).2.2.2)⟩
    · intro i j hij
      have hs_eq : B + (s i - B) = s i :=
        Ordinal.add_sub_cancel_of_le (hgt.trans ((hms i).1.trans (hms i).2.1)).le
      have hm_eq : B + (m j - B) = m j :=
        Ordinal.add_sub_cancel_of_le (hgt.trans (hms j).1).le
      exact (add_lt_add_iff_left B).1 (by rw [hs_eq, hm_eq]; exact hord i j hij)
    · intro j₁ j₂ hj
      have hg1 : B + (g j₁ - B) = g j₁ := Ordinal.add_sub_cancel_of_le (hgt.trans (hg j₁).1).le
      have hg2 : B + (g j₂ - B) = g j₂ := Ordinal.add_sub_cancel_of_le (hgt.trans (hg j₂).1).le
      exact (add_lt_add_iff_left B).1 (by rw [hg1, hg2]; exact hg_mono hj)
    · intro j
      have hg_eq : B + (g j - B) = g j := Ordinal.add_sub_cancel_of_le (hgt.trans (hg j).1).le
      have hu'g : u' < g j - B := (add_lt_add_iff_left B).1 (by rw [hu_eq, hg_eq]; exact (hg j).1)
      refine ⟨hu'g, fun i => ?_,
        (hX.mul_nat_shift hR (r' + 1) hu'_pos hu'g.le).2.1 (by rw [hu_eq, hg_eq]; exact (hg j).2.2)⟩
      have hs_eq : B + (s i - B) = s i :=
        Ordinal.add_sub_cancel_of_le (hgt.trans ((hms i).1.trans (hms i).2.1)).le
      exact (add_lt_add_iff_left B).1 (by rw [hs_eq, hg_eq]; exact (hg j).2.1 i)

/-- Transfer `no_cofinal_rowTwo` across `X * ω` for any `ShiftWall rows X`. -/
private theorem no_cofinal_rowTwo_lt_mul_omega (hR : presents (· ≤ 2) false rows)
    {X : Ord} (hX : ShiftWall rows X)
    (hno : ∀ {y : Ord}, 0 < y → y ≤ X → ¬ (∀ a < y, ∃ x, a < x ∧ x < y ∧ rows 2 x y))
    {y : Ord} (hy0 : 0 < y) (hy : y < X * ω) :
    ¬ (∀ a < y, ∃ x, a < x ∧ x < y ∧ rows 2 x y) := by
  obtain ⟨r0, hr0⟩ := exists_mul_nat_lt_of_lt_mul_omega hy
  have hex : ∃ r : ℕ, y ≤ X * ((r + 1 : ℕ) : Ord) :=
    ⟨r0, hr0.le.trans (mul_le_mul_right (Nat.cast_le.2 (Nat.le_succ r0)) X)⟩
  classical
  let r := Nat.find hex
  have hr_le : y ≤ X * ((r + 1 : ℕ) : Ord) := Nat.find_spec hex
  cases hr_eq : r with
  | zero =>
    rw [hr_eq] at hr_le
    exact hno hy0 (by simpa using hr_le)
  | succ r' =>
    have hgt : X * ((r' + 1 : ℕ) : Ord) < y :=
      not_le.1 (Nat.find_min hex (by change r' < r; omega))
    let B := X * ((r' + 1 : ℕ) : Ord)
    let y' := y - B
    have hy_eq : B + y' = y := Ordinal.add_sub_cancel_of_le hgt.le
    have hy'_pos : 0 < y' := (add_lt_add_iff_left B).1 (by rw [add_zero, hy_eq]; exact hgt)
    have hy'_le : y' ≤ X := (add_le_add_iff_left B).1 (by
      rw [hy_eq]
      have hB : B + X = X * (((r' + 1) + 1 : ℕ) : Ord) := by
        simp only [B, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [hB, ← hr_eq]; exact hr_le)
    intro hcof
    refine hno hy'_pos hy'_le fun a' ha' => ?_
    obtain ⟨x, hax, hxy, h2xy⟩ := hcof (B + a') (by rw [← hy_eq]; exact (add_lt_add_iff_left B).2 ha')
    have hBx : B < x := lt_of_le_of_lt le_self_add hax
    let x' := x - B
    have hx_eq : B + x' = x := Ordinal.add_sub_cancel_of_le hBx.le
    have hx'_pos : 0 < x' := (add_lt_add_iff_left B).1 (by rw [add_zero, hx_eq]; exact hBx)
    have ha'x' : a' < x' := (add_lt_add_iff_left B).1 (by rw [hx_eq]; exact hax)
    have hx'y' : x' < y' := (add_lt_add_iff_left B).1 (by rw [hx_eq, hy_eq]; exact hxy)
    exact ⟨x', ha'x', hx'y', (hX.mul_nat_shift hR (r' + 1) hx'_pos hx'y'.le).2.1 (by rwa [hx_eq, hy_eq])⟩

/-! ### 2b. `BlockProfile` for `L m`, `Stage2` Bundle, and Base Case `k = 0` -/

private theorem L_add_offB_zero (m q : ℕ) :
    L m + offB 0 q = coreBound * (ω ^ (m : Ord) + ((q + 1 : ℕ) : Ord)) := by
  simp [L, offB, mul_add]

private theorem L_add_offBase_zero (m q : ℕ) :
    L m + offBase 0 q = L m + coreBound * (q : Ord) := by
  cases q with
  | zero => simp [offBase]
  | succ q' => simp [offBase, offB]

private theorem L_no_rowOne_above_T (hR : presents (· ≤ 2) false rows) (m : ℕ) {u z : Ord}
    (hLu : L m < u) (huT : u ≤ T m) (hTz : T m < z) : ¬ rows 1 u z := by
  cases m with
  | zero =>
    rw [L_zero] at hLu; rw [T_zero] at huT
    exact absurd (hLu.trans_le huT) (lt_irrefl _)
  | succ m' =>
    have huT' : u ≤ L (m' + 1) + coreBound * ((m' + 1 : ℕ) : Ord) := by rwa [← T_eq_L_add]
    let d := u - L (m' + 1)
    have hu_eq : L (m' + 1) + d = u := Ordinal.add_sub_cancel_of_le hLu.le
    have hd_pos : 0 < d := (add_lt_add_iff_left _).1 (by rw [add_zero, hu_eq]; exact hLu)
    have hd_le : d ≤ coreBound * ((m' + 1 : ℕ) : Ord) :=
      (add_le_add_iff_left _).1 (by rwa [hu_eq])
    have hex : ∃ q : ℕ, d ≤ coreBound * ((q + 1 : ℕ) : Ord) := ⟨m', hd_le⟩
    classical
    let q := Nat.find hex
    have hq_le : d ≤ coreBound * ((q + 1 : ℕ) : Ord) := Nat.find_spec hex
    have hq_le_m : q ≤ m' := Nat.find_min' hex hd_le
    have hq_lt : q < m' + 1 := Nat.lt_succ_of_le hq_le_m
    rcases hq_le.eq_or_lt with hEq | hLt
    · have hu_branch : u = coreBound * (ω ^ ((m' + 1 : ℕ) : Ord) + ((q + 1 : ℕ) : Ord)) := by
        rw [← hu_eq, hEq, L, mul_add]
      rw [hu_branch]
      exact L_target_not_rowOne hR (m' + 1) ⟨q, hq_lt⟩
        (lt_of_le_of_lt (by rw [← hu_branch]; exact huT) hTz)
    · have hbase_lt : coreBound * (q : Ord) < d := by
        cases hq_eq : q with
        | zero => simpa using hd_pos
        | succ q' => exact not_le.1 (Nat.find_min hex (by change q' < q; omega))
      apply no_rowOne_from_interior_core hR (base := L (m' + 1) + coreBound * (q : Ord))
      · rw [← hu_eq]; exact (add_lt_add_iff_left _).2 hbase_lt
      · rw [← hu_eq, add_assoc, ← mul_add_one, ← Nat.cast_succ]
        exact (add_lt_add_iff_left _).2 hLt
      · rw [add_assoc, ← mul_add_one, ← Nat.cast_succ]
        have hle_T : L (m' + 1) + coreBound * ((q + 1 : ℕ) : Ord) ≤ T (m' + 1) := by
          rw [T_eq_L_add]
          exact (add_le_add_iff_left _).2 (mul_le_mul_right (Nat.cast_le.2 hq_lt) coreBound)
        exact hle_T.trans hTz.le
      · exact fun ha hab hb => L_block_shift hR (m' + 1) ⟨q, hq_lt⟩ ha hab hb

private theorem L_const_and_noCross (hR : presents (· ≤ 2) false rows) (m : ℕ) :
    (∀ {u p q : Ord}, u < L m → L m ≤ p → L m ≤ q → (rows 1 u p ↔ rows 1 u q)) ∧
    (∀ {u z : Ord}, u < L m → L m ≤ z → ¬ rows 2 u z) := by
  cases m with
  | zero =>
    rw [L_zero]
    refine ⟨fun hu hp hq => ?_, fun hu hz => ?_⟩
    · have hnp : ¬ rows 1 _ _ := fun h => coreBound_min1_of hR _ hu (rows1_between hR hu.le hp h)
      have hnq : ¬ rows 1 _ _ := fun h => coreBound_min1_of hR _ hu (rows1_between hR hu.le hq h)
      exact iff_of_false hnp hnq
    · exact fun h2 => coreBound_min1_of hR _ hu (rows1_between hR hu.le hz (rows2_rows1 hR h2))
  | succ m' =>
    have hWL : WallLimit rows (L (m' + 1)) := by
      rw [← T_mul_omega_eq_L_succ m']
      exact WallLimit.of_mul_omega hR (T_shiftWall hR m') (coreBound_le_T m')
    exact ⟨fun hu hp hq => hWL.const_lt hu hp hq, fun hu hz => hWL.no_rowTwo_crossing hu hz⟩

private theorem L_blockProfile (hR : presents (· ≤ 2) false rows) (m : ℕ) :
    BlockProfile rows (L m) 0 m :=
  { L_rowOne := fun hy => L_rowOne_all hR m hy
    B_rowTwo := fun i => i.elim0
    B_no1 := fun i => i.elim0
    B_shift := fun i => i.elim0
    M_rowTwo := fun i => i.elim0
    M_succ := fun i => i.elim0
    M_no1_above := fun i => i.elim0
    tail_rowTwo := fun q => by rw [L_add_offB_zero]; exact L_rowTwo_branch hR m q
    tail_no1 := fun q {z} hz => by
      rw [L_add_offB_zero] at hz ⊢; exact L_target_not_rowOne hR m q hz
    tail_shift := fun q {a b} ha hab hb => by
      rw [L_add_offBase_zero]
      rcases (Nat.lt_succ_iff.1 q.2).lt_or_eq with hlt | hEq
      · cases m with
        | zero => exact absurd hlt (Nat.not_lt_zero _)
        | succ m' => exact L_block_shift hR (m' + 1) ⟨q.1, hlt⟩ ha hab hb
      · rw [hEq, ← T_eq_L_add m]
        exact T_shift hR m ha hab
    no_inner2 := fun {α} hα0 hαlt h2 => by
      have hgt : coreBound * ω ^ (m : Ord) < L m + α := by
        simpa [L] using lt_add_of_pos_right (L m) hα0
      obtain ⟨q, hq⟩ := (L_rowTwo_targets_iff hR m hgt).1 h2
      refine Or.inr (Or.inr ⟨q, ?_⟩)
      exact (add_left_cancel (a := L m) (by rw [L_add_offB_zero]; exact hq)) }

/-- Inductive stage at `(k, n)` capturing the complete `<₁`/`<₂` structure of
`L2 k n := coreBound * ω ^ (ω * (k + 1) + n)` through `T2 k n := P2 k n n`. -/
private structure Stage2 (rows : Rows) (k n : ℕ) : Prop where
  L_rowOne : ∀ {y : Ord}, L2 k n ≤ y → rows 1 (L2 k n) y
  L_const_lt : ∀ {u p q : Ord}, u < L2 k n → L2 k n ≤ p → L2 k n ≤ q →
    (rows 1 u p ↔ rows 1 u q)
  L_no_rowTwo_crossing : ∀ {u z : Ord}, u < L2 k n → L2 k n ≤ z → ¬ rows 2 u z
  B_rowTwo : ∀ (i : Fin (k + 1)) (m : ℕ), rows 2 (L2 k n) (B2 k n i.1 m)
  B_unique : ∀ (i : Fin (k + 1)) (m : ℕ) {u : Ord}, u < B2 k n i.1 m →
    (rows 2 u (B2 k n i.1 m) ↔ u = L2 k n)
  B_no_rowOne : ∀ (i : Fin (k + 1)) (m : ℕ) {z : Ord}, B2 k n i.1 m < z →
    ¬ rows 1 (B2 k n i.1 m) z
  B_shift : ∀ (i : Fin (k + 1)) (m : ℕ) {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
    (rows 1 (Bbase2 k n i.1 m + a) (Bbase2 k n i.1 m + b) ↔ rows 1 a b) ∧
    (rows 2 (Bbase2 k n i.1 m + a) (Bbase2 k n i.1 m + b) ↔ rows 2 a b)
  M_rowTwo : ∀ (i : Fin (k + 1)), rows 2 (L2 k n) (M2 k n i.1)
  M_unique : ∀ (i : Fin (k + 1)) {u : Ord}, u < M2 k n i.1 →
    (rows 2 u (M2 k n i.1) ↔ u = L2 k n)
  M_rowOne_succ : ∀ (i : Fin (k + 1)), rows 1 (M2 k n i.1) (M2 k n i.1 + 1)
  M_no_rowOne_above : ∀ (i : Fin (k + 1)) {z : Ord}, M2 k n i.1 + 1 < z →
    ¬ rows 1 (M2 k n i.1) z
  P_rowTwo : ∀ (j : Fin n), rows 2 (L2 k n) (P2 k n (j.1 + 1))
  P_unique : ∀ (j : Fin n) {u : Ord}, u < P2 k n (j.1 + 1) →
    (rows 2 u (P2 k n (j.1 + 1)) ↔ u = L2 k n)
  P_no_rowOne : ∀ (j : Fin n) {z : Ord}, P2 k n (j.1 + 1) < z →
    ¬ rows 1 (P2 k n (j.1 + 1)) z
  P_shift : ∀ (j : Fin n) {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
    (rows 1 (P2 k n j.1 + a) (P2 k n j.1 + b) ↔ rows 1 a b) ∧
    (rows 2 (P2 k n j.1 + a) (P2 k n j.1 + b) ↔ rows 2 a b)
  L_targets_iff : ∀ {y : Ord}, L2 k n < y →
    (rows 2 (L2 k n) y ↔
      (∃ i : Fin (k + 1), ∃ m : ℕ, y = B2 k n i.1 m) ∨
      (∃ i : Fin (k + 1), y = M2 k n i.1) ∨
      (∃ j : Fin n, y = P2 k n (j.1 + 1)))
  no_rowOne_above_T : ∀ {u z : Ord}, L2 k n < u → u ≤ T2 k n → T2 k n < z → ¬ rows 1 u z
  wall : ShiftWall rows (T2 k n)
  no_p3ChainFork : ∀ {u : Ord}, u ≤ T2 k n → (∀ {z : Ord}, u ≤ z → rows 1 u z) →
    ¬ P3ChainFork rows (k + 1) (n + 1) u
  no_next_p3Chain : ∀ {u : Ord}, u ≤ T2 k n → (∀ {z : Ord}, u ≤ z → rows 1 u z) →
    ¬ P3ChainFork rows (k + 2) 0 u
  no_cofinal_rowTwo : ∀ {y : Ord}, 0 < y → y ≤ T2 k n →
    ¬ (∀ a < y, ∃ x, a < x ∧ x < y ∧ rows 2 x y)

private theorem Stage2.blockProfile (hR : presents (· ≤ 2) false rows) {k n : ℕ}
    (st : Stage2 rows k n) : BlockProfile rows (L2 k n) (k + 1) n :=
  { L_rowOne := fun hy => st.L_rowOne hy
    B_rowTwo := fun i q => st.B_rowTwo i q
    B_no1 := fun i q {_} hz => st.B_no_rowOne i q hz
    B_shift := fun i q {_ _} ha hab hb => by rw [L2_add_offBase]; exact st.B_shift i q ha hab hb
    M_rowTwo := fun i => st.M_rowTwo i
    M_succ := fun i => st.M_rowOne_succ i
    M_no1_above := fun i {_} hz => st.M_no_rowOne_above i hz
    tail_rowTwo := fun q => st.P_rowTwo q
    tail_no1 := fun q {_} hz => st.P_no_rowOne q hz
    tail_shift := fun q {_ _} ha hab hb => by
      rw [L2_add_offBase_post]
      rcases (Nat.lt_succ_iff.1 q.2).lt_or_eq with hlt | hEq
      · exact st.P_shift ⟨q.1, hlt⟩ ha hab hb
      · rw [hEq]; exact st.wall.shift hR ha hab
    no_inner2 := fun {α} hα0 _ h2 => by
      have hgt : L2 k n < L2 k n + α := lt_add_of_pos_right _ hα0
      rcases (st.L_targets_iff hgt).1 h2 with ⟨i, q, hEq⟩ | ⟨i, hEq⟩ | ⟨q, hEq⟩
      · exact Or.inl ⟨i, q, add_left_cancel hEq⟩
      · exact Or.inr (Or.inl ⟨i, add_left_cancel hEq⟩)
      · exact Or.inr (Or.inr ⟨q, add_left_cancel hEq⟩) }

private theorem no_p3ChainFork_below_T (hR : presents (· ≤ 2) false rows) :
    ∀ m : ℕ, ∀ {u : Ord}, u ≤ T m → (∀ {z : Ord}, u ≤ z → rows 1 u z) →
      ¬ P3ChainFork rows 1 0 u
  | 0, u => fun hu h1 hfork => by
    rw [T_zero] at hu
    rcases hu.lt_or_eq with hlt | rfl
    · exact coreBound_min1_of hR u hlt (h1 hlt.le)
    · rcases hfork with ⟨m, s, hms, _⟩
      exact not_rowTwo_from_coreBound hR (hms 0).1 (hms 0).2.2.1
  | m + 1, u => fun hu h1 hfork => by
    rcases lt_trichotomy u (L (m + 1)) with huL | rfl | hLu
    · have huL' : u < T m * ω := by rwa [T_mul_omega_eq_L_succ m]
      exact no_p3ChainFork_lt_mul_omega hR (T_shiftWall hR m)
        (fun hu' h1' => no_p3ChainFork_below_T hR m hu' h1') huL' h1 hfork
    · rcases hfork with ⟨mf, sf, hms, _⟩
      have h2 := (hms 0).2.2.1
      have hgt : coreBound * ω ^ ((m + 1 : ℕ) : Ord) < mf 0 := (hms 0).1
      obtain ⟨i, hi⟩ := (L_rowTwo_targets_iff hR (m + 1) hgt).1 h2
      exact L_target_not_rowOne hR (m + 1) i (hi ▸ (hms 0).2.1) (hi ▸ (hms 0).2.2.2)
    · exact L_no_rowOne_above_T hR (m + 1) hLu hu (lt_add_one _) (h1 (hu.trans (lt_add_one _).le))

private theorem no_p3ChainFork_below_Lw (hR : presents (· ≤ 2) false rows) {u : Ord}
    (hu : u < coreBound * ω ^ ω) (h1 : ∀ {z : Ord}, u ≤ z → rows 1 u z) :
    ¬ P3ChainFork rows 1 0 u := by
  obtain ⟨m, hm⟩ := exists_T_gt_of_lt_omega_pow_omega hu
  exact no_p3ChainFork_below_T hR m hm.le h1

private theorem rows_eq_S2 (hR : presents (· ≤ 2) false rows) :
    (∀ a b, rows 1 a b ↔ S2 1 a b) ∧ (∀ a b, rows 2 a b ↔ S2 2 a b) := by
  have h1 := RnWilken313.agree hR
  have h2 := RnWilken313.agree S2_presents
  exact ⟨fun a b => by rw [h1.1, h2.1], fun a b => by rw [h1.2, h2.2]⟩

private theorem stage2_zero_no_above (hR : presents (· ≤ 2) false rows) (n : ℕ) {u z : Ord}
    (hLu : Lω n < u) (huT : u ≤ Tω n) (hTz : Tω n < z) : ¬ rows 1 u z := by
  rcases lt_trichotomy u (Mω n) with huM | rfl | hMu
  · obtain ⟨m, hm⟩ := RnBeyondCoreOmegaMulTwo.exists_Bω_gt_of_lt_Mω n huM
    have hex : ∃ m : ℕ, u ≤ Bω n (m + 1) := ⟨m, hm.le.trans (Bω_strictMono n (Nat.lt_succ_self m)).le⟩
    classical
    let q := Nat.find hex
    have hq_le : u ≤ Bω n (q + 1) := Nat.find_spec hex
    rcases hq_le.eq_or_lt with hEq | hLt
    · rw [hEq]
      exact Bω_succ_not_rowOne hR n q (((Bω_lt_Mω n (q + 1)).trans (Mω_lt_Pω n n)).trans hTz)
    · have hbase_lt : Bω n q < u := by
        cases hq_eq : q with
        | zero => rwa [Bω_zero]
        | succ q' => exact not_le.1 (Nat.find_min hex (by change q' < q; omega))
      exact no_rowOne_from_interior_core hR hbase_lt (Bω_succ n q ▸ hLt)
        (Bω_succ n q ▸ (((Bω_lt_Mω n (q + 1)).trans (Mω_lt_Pω n n)).trans hTz).le)
        (fun ha hab hb => Bω_block_shift hR n q ha hab hb)
  · exact Mω_not_rowOne_above_succ hR n ((Pω_strictMono n |>.monotone (Nat.zero_le n)).trans_lt hTz)
  · have hM1_le : Mω n + 1 ≤ u := Order.add_one_le_iff.2 hMu
    rcases hM1_le.eq_or_lt with hEq | hGt
    · rw [← hEq]; exact not_rows1_succ hR ((Pω_strictMono n |>.monotone (Nat.zero_le n)).trans_lt hTz)
    · have hex : ∃ j : ℕ, u ≤ Pω n (j + 1) := by
        cases n with
        | zero => exact absurd (hGt.trans_le huT) (lt_irrefl _)
        | succ n' => exact ⟨n', huT⟩
      classical
      let j := Nat.find hex
      have hj_le : u ≤ Pω n (j + 1) := Nat.find_spec hex
      have hj_lt_n : j < n := by
        cases n with
        | zero => exact absurd (hGt.trans_le huT) (lt_irrefl _)
        | succ n' => exact Nat.lt_succ_of_le (Nat.find_min' hex huT)
      rcases hj_le.eq_or_lt with hEq | hLt
      · rw [hEq]
        exact Pω_succ_not_rowOne hR n ⟨j, hj_lt_n⟩
          (((Pω_strictMono n).monotone (Nat.succ_le_of_lt hj_lt_n)).trans_lt hTz)
      · have hbase_lt : Pω n j < u := by
          cases hj_eq : j with
          | zero => exact hGt
          | succ j' => exact not_le.1 (Nat.find_min hex (by change j' < j; omega))
        have hPbase_eq : Pbase n j = Pω n j := rfl
        exact no_rowOne_from_interior_core hR hbase_lt (Pω_succ n j ▸ hLt)
          (Pω_succ n j ▸ (((Pω_strictMono n).monotone (Nat.succ_le_of_lt hj_lt_n)).trans_lt hTz).le)
          (fun ha hab hb => by rw [← hPbase_eq]; exact Pω_block_shift hR n ⟨j, hj_lt_n⟩ ha hab hb)

private theorem stage2_zero_no_forks (hR : presents (· ≤ 2) false rows) :
    ∀ n : ℕ,
      (∀ {u : Ord}, u ≤ Tω n → (∀ {z : Ord}, u ≤ z → rows 1 u z) → ¬ P3ChainFork rows 1 (n + 1) u) ∧
      (∀ {u : Ord}, u ≤ Tω n → (∀ {z : Ord}, u ≤ z → rows 1 u z) → ¬ P3ChainFork rows 2 0 u)
  | 0 => by
    have hL_no : ∀ {p q : ℕ}, (p ≥ 2 ∨ (p = 1 ∧ q ≥ 1)) → ¬ P3ChainFork rows p q (Lω 0) := by
      rintro p q hpq ⟨mf, sf, hms, hord, g, hg_mono, hg⟩
      have hm_eq : ∀ i : Fin p, mf i = Mω 0 := fun i => by
        rcases (Lω_rowTwo_targets_iff hR 0 (hms i).1).1 (hms i).2.2.1 with ⟨m, hEq⟩ | hEq | ⟨j, _⟩
        · exact absurd (hEq ▸ (hms i).2.2.2) (Bω_succ_not_rowOne hR 0 m (hEq ▸ (hms i).2.1))
        · exact hEq
        · exact j.elim0
      rcases hpq with hp2 | ⟨rfl, hq1⟩
      · have h01 : mf ⟨0, by omega⟩ < mf ⟨1, by omega⟩ :=
          (hms ⟨0, by omega⟩).2.1.trans (hord ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.2 Nat.zero_lt_one))
        rw [hm_eq ⟨0, by omega⟩, hm_eq ⟨1, by omega⟩] at h01
        exact lt_irrefl _ h01
      · have hgt : Mω 0 < g ⟨0, hq1⟩ := by
          rw [← hm_eq ⟨0, Nat.zero_lt_one⟩]
          exact (hms ⟨0, Nat.zero_lt_one⟩).2.1.trans ((hg ⟨0, hq1⟩).2.1 ⟨0, Nat.zero_lt_one⟩)
        rcases (Lω_rowTwo_targets_iff hR 0 (hg ⟨0, hq1⟩).1).1 (hg ⟨0, hq1⟩).2.2 with ⟨m, hEq⟩ | hEq | ⟨j, _⟩
        · rw [hEq] at hgt; exact (Bω_lt_Mω 0 (m + 1)).not_gt hgt
        · rw [hEq] at hgt; exact lt_irrefl _ hgt
        · exact j.elim0
    refine ⟨fun {u} hu h1 hfork => ?_, fun {u} hu h1 hfork => ?_⟩
    · rcases lt_trichotomy u (Lω 0) with huL | rfl | hLu
      · rw [Lω_zero] at huL
        exact no_p3ChainFork_below_Lw hR huL h1 (P3ChainFork.mono_n (Nat.zero_le 1) hfork)
      · exact hL_no (Or.inr ⟨rfl, le_rfl⟩) hfork
      · exact stage2_zero_no_above hR 0 hLu hu (lt_add_one _) (h1 (hu.trans (lt_add_one _).le))
    · rcases lt_trichotomy u (Lω 0) with huL | rfl | hLu
      · rw [Lω_zero] at huL
        exact no_p3ChainFork_below_Lw hR huL h1 (P3ChainFork.mono_k (by decide) hfork)
      · exact hL_no (Or.inl le_rfl) hfork
      · exact stage2_zero_no_above hR 0 hLu hu (lt_add_one _) (h1 (hu.trans (lt_add_one _).le))
  | n + 1 => by
    have ih := stage2_zero_no_forks hR n
    have hL_no1 : ¬ P3ChainFork rows 1 (n + 2) (Lω (n + 1)) := by
      rintro ⟨mf, sf, hms, _, g, hg_mono, hg⟩
      have hm0 : mf 0 = Mω (n + 1) := by
        rcases (Lω_rowTwo_targets_iff hR (n + 1) (hms 0).1).1 (hms 0).2.2.1 with ⟨m, hEq⟩ | hEq | ⟨j, hEq⟩
        · exact absurd (hEq ▸ (hms 0).2.2.2) (Bω_succ_not_rowOne hR (n + 1) m (hEq ▸ (hms 0).2.1))
        · exact hEq
        · exact absurd (hEq ▸ (hms 0).2.2.2) (Pω_succ_not_rowOne hR (n + 1) j (hEq ▸ (hms 0).2.1))
      have hidx : ∀ r : Fin (n + 2), ∃ j : Fin (n + 1), g r = Pω (n + 1) (j.1 + 1) := fun r => by
        have hgt : Mω (n + 1) < g r := by
          rw [← hm0]; exact (hms 0).2.1.trans ((hg r).2.1 0)
        rcases (Lω_rowTwo_targets_iff hR (n + 1) (hg r).1).1 (hg r).2.2 with ⟨m, hEq⟩ | hEq | ⟨j, hEq⟩
        · rw [hEq] at hgt; exact absurd hgt (Bω_lt_Mω (n + 1) (m + 1)).not_gt
        · rw [hEq] at hgt; exact absurd hgt (lt_irrefl _)
        · exact ⟨j, hEq⟩
      choose f hf using hidx
      have hf_inj : Function.Injective f := fun r₁ r₂ hEq => by
        apply hg_mono.injective
        rw [hf r₁, hf r₂, hEq]
      have hcard := Fintype.card_le_of_injective f hf_inj
      simp at hcard
    have hL_no2 : ¬ P3ChainFork rows 2 0 (Lω (n + 1)) := by
      rintro ⟨mf, sf, hms, hord, _, _, _⟩
      have hm_eq : ∀ i : Fin 2, mf i = Mω (n + 1) := fun i => by
        rcases (Lω_rowTwo_targets_iff hR (n + 1) (hms i).1).1 (hms i).2.2.1 with ⟨m, hEq⟩ | hEq | ⟨j, hEq⟩
        · exact absurd (hEq ▸ (hms i).2.2.2) (Bω_succ_not_rowOne hR (n + 1) m (hEq ▸ (hms i).2.1))
        · exact hEq
        · exact absurd (hEq ▸ (hms i).2.2.2) (Pω_succ_not_rowOne hR (n + 1) j (hEq ▸ (hms i).2.1))
      have h01 : mf 0 < mf 1 := (hms 0).2.1.trans (hord 0 1 (by decide))
      rw [hm_eq 0, hm_eq 1] at h01
      exact lt_irrefl _ h01
    refine ⟨fun {u} hu h1 hfork => ?_, fun {u} hu h1 hfork => ?_⟩
    · rcases lt_trichotomy u (Lω (n + 1)) with huL | rfl | hLu
      · have huL' : u < Tω n * ω := by rwa [Tω_mul_omega_eq_Lω_succ n]
        exact no_p3ChainFork_lt_mul_omega hR (Tω_shiftWall hR n) ih.1 huL' h1
          (P3ChainFork.mono_n (Nat.le_succ (n + 1)) hfork)
      · exact hL_no1 hfork
      · exact stage2_zero_no_above hR (n + 1) hLu hu (lt_add_one _) (h1 (hu.trans (lt_add_one _).le))
    · rcases lt_trichotomy u (Lω (n + 1)) with huL | rfl | hLu
      · have huL' : u < Tω n * ω := by rwa [Tω_mul_omega_eq_Lω_succ n]
        exact no_p3ChainFork_lt_mul_omega hR (Tω_shiftWall hR n) ih.2 huL' h1 hfork
      · exact hL_no2 hfork
      · exact stage2_zero_no_above hR (n + 1) hLu hu (lt_add_one _) (h1 (hu.trans (lt_add_one _).le))

private theorem stage2_zero (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    Stage2 rows 0 n := by
  have hWL : WallLimit rows (L2 0 n) := by
    rw [L2_zero]
    cases n with
    | zero =>
      rw [Lω_zero]
      exact WallLimit.of_iSup Lw_pos T (fun m => T_shiftWall hR m) coreBound_le_T
        (fun m => by
          have h1 : T m * 2 < L (m + 1) := by
            rw [← T_mul_omega_eq_L_succ m]
            exact mul_lt_mul_of_pos_left (by simpa using Ordinal.natCast_lt_omega0 2) (T_pos m)
          exact h1.trans (L_lt_mul_omega_pow_omega (m + 1)))
        (fun x hx => exists_T_gt_of_lt_omega_pow_omega hx)
    | succ n' =>
      rw [← Tω_mul_omega_eq_Lω_succ n']
      exact WallLimit.of_mul_omega hR (Tω_shiftWall hR n') (coreBound_le_Tω n')
  refine
    { L_rowOne := fun hy => by rw [L2_zero] at hy ⊢; exact Lω_rowOne_all hR n hy
      L_const_lt := fun hu hp hq => hWL.const_lt hu hp hq
      L_no_rowTwo_crossing := fun hu hz => hWL.no_rowTwo_crossing hu hz
      B_rowTwo := fun i m => by
        have hi : i.1 = 0 := Nat.lt_one_iff.1 i.2
        rw [hi, L2_zero, B2_zero]; exact Lω_rowTwo_Bω hR n m
      B_unique := fun i m {u} hu => by
        have hi : i.1 = 0 := Nat.lt_one_iff.1 i.2
        rw [hi, B2_zero] at hu ⊢; rw [L2_zero]; exact Bω_succ_unique_pred hR n m hu
      B_no_rowOne := fun i m {z} hz => by
        have hi : i.1 = 0 := Nat.lt_one_iff.1 i.2
        rw [hi, B2_zero] at hz ⊢; exact Bω_succ_not_rowOne hR n m hz
      B_shift := fun i m {_ _} ha hab hb => by
        have hi : i.1 = 0 := Nat.lt_one_iff.1 i.2
        rw [hi, Bbase2_zero]; exact Bω_block_shift hR n m ha hab hb
      M_rowTwo := fun i => by
        have hi : i.1 = 0 := Nat.lt_one_iff.1 i.2
        rw [hi, L2_zero, M2_zero]; exact Lω_rowTwo_Mω hR n
      M_unique := fun i {u} hu => by
        have hi : i.1 = 0 := Nat.lt_one_iff.1 i.2
        rw [hi, M2_zero] at hu ⊢; rw [L2_zero]; exact Mω_unique_pred hR n hu
      M_rowOne_succ := fun i => by
        have hi : i.1 = 0 := Nat.lt_one_iff.1 i.2
        rw [hi, M2_zero]; exact Mω_rowOne_succ hR n
      M_no_rowOne_above := fun i {z} hz => by
        have hi : i.1 = 0 := Nat.lt_one_iff.1 i.2
        rw [hi, M2_zero] at hz ⊢; exact Mω_not_rowOne_above_succ hR n hz
      P_rowTwo := fun j => by
        rw [L2_zero, P2_zero_eq]; exact Lω_rowTwo_Pω hR n j
      P_unique := fun j {u} hu => by
        rw [P2_zero_eq] at hu ⊢; rw [L2_zero]; exact Pω_succ_unique_pred hR n j hu
      P_no_rowOne := fun j {z} hz => by
        rw [P2_zero_eq] at hz ⊢; exact Pω_succ_not_rowOne hR n j hz
      P_shift := fun j {_ _} ha hab hb => by
        rw [P2_zero_eq]; exact Pω_block_shift hR n j ha hab hb
      L_targets_iff := fun {y} hy => by
        rw [L2_zero] at hy ⊢
        rw [Lω_rowTwo_targets_iff hR n hy]
        constructor
        · rintro (⟨m, rfl⟩ | rfl | ⟨j, rfl⟩)
          · exact Or.inl ⟨⟨0, Nat.zero_lt_one⟩, m, (B2_zero n m).symm⟩
          · exact Or.inr (Or.inl ⟨⟨0, Nat.zero_lt_one⟩, (M2_zero n).symm⟩)
          · exact Or.inr (Or.inr ⟨j, (P2_zero_eq n (j.1 + 1)).symm⟩)
        · rintro (⟨i, m, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩)
          · have hi : i.1 = 0 := Nat.lt_one_iff.1 i.2
            exact Or.inl ⟨m, by rw [hi, B2_zero]⟩
          · have hi : i.1 = 0 := Nat.lt_one_iff.1 i.2
            exact Or.inr (Or.inl (by rw [hi, M2_zero]))
          · exact Or.inr (Or.inr ⟨j, P2_zero_eq n (j.1 + 1)⟩)
      no_rowOne_above_T := fun hLu huT hTz => by
        rw [L2_zero] at hLu; rw [T2_zero_eq] at huT hTz
        exact stage2_zero_no_above hR n hLu huT hTz
      wall := by rw [T2_zero_eq]; exact Tω_shiftWall hR n
      no_p3ChainFork := fun hu h1 => by
        rw [T2_zero_eq] at hu; exact (stage2_zero_no_forks hR n).1 hu h1
      no_next_p3Chain := fun hu h1 => by
        rw [T2_zero_eq] at hu; exact (stage2_zero_no_forks hR n).2 hu h1
      no_cofinal_rowTwo := fun {y} hy0 hyT hcof => by
        rw [T2_zero_eq] at hyT
        have hcofS2 : ∀ a < y, ∃ x, a < x ∧ x < y ∧ S2 2 x y := fun a ha => by
          obtain ⟨x, hax, hxy, h2⟩ := hcof a ha
          exact ⟨x, hax, hxy, (rows_eq_S2 hR).2 x y |>.1 h2⟩
        have hge := RnBeyondCoreOmegaMulTwo.coreBound_mul_omega_pow_omega_mul_two_le_of_cofinal_rowTwo hy0 hcofS2
        exact (hyT.trans_lt (Tω_lt_mul_omega_pow_omega_mul_two n)).not_ge hge }

/-! ### 2c. Reusable Core-Block Extension, `build_stage2`, and Nested Induction `stage2_all` -/

private theorem extend_core_block (hR : presents (· ≤ 2) false rows)
    {L L' T' : Ord} {r m : ℕ}
    (hL : WallLimit rows L)
    (hL'_pos : 0 < L') (hL'_le_T' : L' ≤ T') (hT'_lt : T' + coreBound < L)
    (hT'_sub : T' - L' = offBase r m)
    (hT'_wall : ShiftWall rows T')
    (hL'_const : ∀ {u p q : Ord}, u < L' → L' ≤ p → L' ≤ q → (rows 1 u p ↔ rows 1 u q))
    (hL'_noCross : ∀ {u z : Ord}, u < L' → L' ≤ z → ¬ rows 2 u z)
    (hL'_no_above : ∀ {u z : Ord}, L' < u → u ≤ T' → T' < z → ¬ rows 1 u z)
    (hL'_prof : BlockProfile rows L' r m)
    (hno1_base : ∀ {u z : Ord}, L < u → u ≤ L + offBase r m → L + offBase r m < z → ¬ rows 1 u z)
    (hB_rowTwo : ∀ (i : Fin r) (q : ℕ), rows 2 L (L + offB i.1 q))
    (hB_no1 : ∀ (i : Fin r) (q : ℕ) {z : Ord}, L + offB i.1 q < z → ¬ rows 1 (L + offB i.1 q) z)
    (hB_shift : ∀ (i : Fin r) (q : ℕ) {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
      (rows 1 (L + offBase i.1 q + a) (L + offBase i.1 q + b) ↔ rows 1 a b) ∧
      (rows 2 (L + offBase i.1 q + a) (L + offBase i.1 q + b) ↔ rows 2 a b))
    (hM_rowTwo : ∀ (i : Fin r), rows 2 L (L + offM i.1))
    (hM_succ : ∀ (i : Fin r), rows 1 (L + offM i.1) (L + offM i.1 + 1))
    (hM_no1_above : ∀ (i : Fin r) {z : Ord}, L + offM i.1 + 1 < z → ¬ rows 1 (L + offM i.1) z)
    (htail_rowTwo : ∀ (q : Fin m), rows 2 L (L + offB r q.1))
    (htail_no1 : ∀ (q : Fin m) {z : Ord}, L + offB r q.1 < z → ¬ rows 1 (L + offB r q.1) z)
    (htail_shift : ∀ (q : Fin m) {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
      (rows 1 (L + offBase r q.1 + a) (L + offBase r q.1 + b) ↔ rows 1 a b) ∧
      (rows 2 (L + offBase r q.1 + a) (L + offBase r q.1 + b) ↔ rows 2 a b))
    (hno_inner2_prev : ∀ {α : Ord}, 0 < α → α ≤ offBase r m → rows 2 L (L + α) →
      (∃ i : Fin r, ∃ q : ℕ, α = offB i.1 q) ∨
      (∃ i : Fin r, α = offM i.1) ∨
      (∃ q : Fin m, α = offB r q.1)) :
    (∀ {y : Ord}, L + offBase r m < y → y < L + offB r m → ¬ rows 2 L y) ∧
    (∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
      (rows 1 (L + offBase r m + a) (L + offBase r m + b) ↔ rows 1 a b) ∧
      (rows 2 (L + offBase r m + a) (L + offBase r m + b) ↔ rows 2 a b)) ∧
    rows 2 L (L + offB r m) ∧
    (∀ {u : Ord}, u < L + offB r m → (rows 2 u (L + offB r m) ↔ u = L)) ∧
    (∀ {z : Ord}, L + offB r m < z → ¬ rows 1 (L + offB r m) z) ∧
    (∀ {u z : Ord}, L < u → u ≤ L + offB r m → L + offB r m < z → ¬ rows 1 u z) := by
  let base := L + offBase r m
  let top := L + offB r m
  have htop_eq : base + coreBound = top := by
    simp only [base, top, add_assoc, offBase_add_coreBound]
  have hL_le_base : L ≤ base := le_self_add
  have hbase_lt_top : base < top := by rw [← htop_eq]; exact lt_add_of_pos_right _ coreBound_pos
  have hL_rowOne : ∀ {y : Ord}, L ≤ y → rows 1 L y := fun hy => hL.rowOne_all hR hy
  -- (1) No `<₂` from `L` strictly inside `(base, top)` by well-founded induction
  have hno_inner2 : ∀ y : Ord, base < y → y < top → ¬ rows 2 L y := by
    intro y
    refine wellFounded_lt.induction (C := fun d => base < d → d < top → ¬ rows 2 L d) y
      fun d ih hbd hdt => ?_
    apply hL.noShort_above hR hbd (htop_eq.symm ▸ hdt)
    intro u hub p q hbp hpd hbq hqd
    have hLp : L ≤ p := hL_le_base.trans hbp.le
    have hLq : L ≤ q := hL_le_base.trans hbq.le
    rcases lt_trichotomy u L with huL | rfl | hLu
    · exact ⟨hL.const_lt huL hLp hLq,
        iff_of_false (hL.no_rowTwo_crossing huL hLp) (hL.no_rowTwo_crossing huL hLq)⟩
    · exact ⟨iff_of_true (hL_rowOne hLp) (hL_rowOne hLq),
        iff_of_false (ih p hpd hbp (hpd.trans hdt)) (ih q hqd hbq (hqd.trans hdt))⟩
    · have hnp : ¬ rows 1 u p := hno1_base hLu hub hbp
      have hnq : ¬ rows 1 u q := hno1_base hLu hub hbq
      exact ⟨iff_of_false hnp hnq,
        iff_of_false (fun h => hnp (rows2_rows1 hR h)) (fun h => hnq (rows2_rows1 hR h))⟩
  -- (2) Open block shift `(base, top) ≃ (0, coreBound)`
  have hshift : ∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
      (rows 1 (base + a) (base + b) ↔ rows 1 a b) ∧
      (rows 2 (base + a) (base + b) ↔ rows 2 a b) := fun {a b} ha hab hb => by
    apply shift_of_const_on hR ha hab
    intro u hub p q hbp hp_le hbq hq_le
    have hpt : p < top := hp_le.trans_lt (by rw [← htop_eq]; exact (add_lt_add_iff_left base).2 hb)
    have hqt : q < top := hq_le.trans_lt (by rw [← htop_eq]; exact (add_lt_add_iff_left base).2 hb)
    have hLp : L ≤ p := hL_le_base.trans hbp.le
    have hLq : L ≤ q := hL_le_base.trans hbq.le
    rcases lt_trichotomy u L with huL | rfl | hLu
    · exact ⟨hL.const_lt huL hLp hLq,
        iff_of_false (hL.no_rowTwo_crossing huL hLp) (hL.no_rowTwo_crossing huL hLq)⟩
    · exact ⟨iff_of_true (hL_rowOne hLp) (hL_rowOne hLq),
        iff_of_false (hno_inner2 p hbp hpt) (hno_inner2 q hbq hqt)⟩
    · have hnp : ¬ rows 1 u p := hno1_base hLu hub hbp
      have hnq : ¬ rows 1 u q := hno1_base hLu hub hbq
      exact ⟨iff_of_false hnp hnq,
        iff_of_false (fun h => hnp (rows2_rows1 hR h)) (fun h => hnq (rows2_rows1 hR h))⟩
  -- (3) Build `BlockProfile rows L r m` and transfer `rows 2 L top`
  have hL_prof : BlockProfile rows L r m :=
    { L_rowOne := fun hy => hL_rowOne hy
      B_rowTwo := hB_rowTwo
      B_no1 := hB_no1
      B_shift := hB_shift
      M_rowTwo := hM_rowTwo
      M_succ := hM_succ
      M_no1_above := hM_no1_above
      tail_rowTwo := htail_rowTwo
      tail_no1 := htail_no1
      tail_shift := fun q {_ _} ha hab hb => by
        rcases (Nat.lt_succ_iff.1 q.2).lt_or_eq with hlt | hEq
        · exact htail_shift ⟨q.1, hlt⟩ ha hab hb
        · rw [hEq]; exact hshift ha hab hb
      no_inner2 := fun {α} hα0 hαlt h2 => by
        rcases le_or_gt α (offBase r m) with hle | hgt
        · exact hno_inner2_prev hα0 hle h2
        · exact absurd h2 (hno_inner2 (L + α) ((add_lt_add_iff_left L).2 hgt) ((add_lt_add_iff_left L).2 hαlt)) }
  have h2_top : rows 2 L top := by
    have hres := hL.rowTwo_of_prefix_iso hR hL'_pos hL'_le_T' hT'_lt hT'_wall
      (fun hy => hL'_prof.L_rowOne hy) hL'_const hL'_noCross hL'_no_above
      (by rwa [hT'_sub])
      (fun hd0 hdlt => by
        rw [hT'_sub]
        exact hno_inner2 (base + _) (lt_add_of_pos_right base hd0)
          (by rw [← htop_eq]; exact (add_lt_add_iff_left base).2 hdlt))
      (fun ha hab hb => by rw [hT'_sub]; exact hshift ha hab hb)
      (fun hαβ hβ => by
        rw [hT'_sub, offBase_add_coreBound] at hβ
        exact prefix_iso_of_profile hR hL_prof hL'_prof hαβ hβ)
    rwa [hT'_sub, htop_eq] at hres
  -- (4) Unique `<₂`-predecessor of `top` is `L`
  have huniq : ∀ {u : Ord}, u < top → (rows 2 u top ↔ u = L) := fun {u} hu => by
    constructor
    · intro h2u
      rcases lt_trichotomy u L with huL | rfl | hLu
      · exact absurd h2u (hL.no_rowTwo_crossing huL (hL_le_base.trans hbase_lt_top.le))
      · rfl
      · rcases le_or_gt u base with hub | hbu
        · exact absurd (rows2_rows1 hR h2u) (hno1_base hLu hub hbase_lt_top)
        · exact absurd (rows2_rows1 hR h2u)
            (no_rowOne_from_interior_core hR hbu (htop_eq.symm ▸ hu) (htop_eq.symm ▸ le_rfl)
              (fun ha hab hb => hshift ha hab hb))
    · rintro rfl; exact h2_top
  -- (5) `<₁`-isolation of `top`: `∀ z > top, ¬ rows 1 top z`
  have hno1_top : ∀ {z : Ord}, top < z → ¬ rows 1 top z := fun {z} hz h1 => by
    rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection] at h1
    let F : Finset Ord := {L, base, top}
    have hF : ∀ x ∈ F, x < z := fun x hx => by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (hL_le_base.trans_lt hbase_lt_top).trans hz
      · exact hbase_lt_top.trans hz
      · exact hz
    obtain ⟨f, hmaps, hfix, hpres⟩ := h1.2 F hF
    have hL_in : L ∈ F := by simp [F]
    have hb_in : base ∈ F := by simp [F]
    have ht_in : top ∈ F := by simp [F]
    have hft_lt : f top < top := hmaps top ht_in
    have hb_lt_ft : base < f top := by
      have := (hpres.2.1 base hb_in top ht_in).2 hbase_lt_top
      rwa [hfix base hb_in hbase_lt_top] at this
    have h2_ft : rows 2 L (f top) := by
      have := (hpres.2.2.2 L hL_in top ht_in).2 ((RnWilken313.agree hR).2 ▸ h2_top)
      rwa [hfix L hL_in (hL_le_base.trans_lt hbase_lt_top), ← (RnWilken313.agree hR).2] at this
    exact hno_inner2 (f top) hb_lt_ft hft_lt h2_ft
  -- (6) No `<₁` from `(L, top]` to `> top`
  have hno1_above : ∀ {u z : Ord}, L < u → u ≤ top → top < z → ¬ rows 1 u z := fun {u z} hLu hut htz => by
    rcases le_or_gt u base with hub | hbu
    · exact hno1_base hLu hub (hbase_lt_top.trans htz)
    · rcases hut.eq_or_lt with rfl | hut'
      · exact hno1_top htz
      · exact no_rowOne_from_interior_core hR hbu (htop_eq.symm ▸ hut') (htop_eq.symm ▸ htz.le)
          (fun ha hab hb => hshift ha hab hb)
  exact ⟨fun hy1 hy2 => hno_inner2 _ hy1 hy2, hshift, h2_top, huniq, hno1_top, hno1_above⟩

private theorem WallLimit.isLimit {L : Ord} (hL : WallLimit rows L) :
    ∀ w < L, w + 1 < L := fun w hw => by
  obtain ⟨W, _, _, hwW, hW2⟩ := hL.cofinal w hw
  have hW_lt : W < L := (Ordinal.le_mul_left W (by norm_num : (0 : Ord) < 2)).trans_lt hW2
  exact (Order.add_one_le_iff.2 hwW).trans_lt hW_lt

private theorem strictMono_fin_id {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) :
    ∀ i : Fin k, f i = i := by
  have hge : ∀ i : Fin k, i.1 ≤ (f i).1 := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact Nat.zero_le _
    | succ i' ih =>
      have hlt : (f ⟨i', Nat.lt_of_succ_lt hi⟩).1 < (f ⟨i' + 1, hi⟩).1 :=
        hf (Fin.mk_lt_mk.2 (Nat.lt_succ_self i'))
      have h1 := ih (Nat.lt_of_succ_lt hi)
      dsimp at h1 ⊢; omega
  have hle : ∀ i : Fin k, (f i).1 ≤ i.1 := by
    intro i
    by_contra hgt
    have hlt : i.1 < (f i).1 := not_le.1 hgt
    have hstep : ∀ d : ℕ, (h : i.1 + d < k) → i.1 + d < (f ⟨i.1 + d, h⟩).1 := by
      intro d
      induction d with
      | zero => intro _; simpa using hlt
      | succ d' ihd =>
        intro hd
        have hprev := ihd (by omega)
        have hinc : (f ⟨i.1 + d', by omega⟩).1 < (f ⟨i.1 + (d' + 1), hd⟩).1 :=
          hf (Fin.mk_lt_mk.2 (by omega))
        omega
    have hlast := hstep (k - 1 - i.1) (by omega)
    have hbound := (f ⟨i.1 + (k - 1 - i.1), by omega⟩).2
    omega
  intro i
  exact Fin.ext (le_antisymm (hle i) (hge i))

/-- Prefix of `r` completed `ω`-blocks above `L`. -/
private structure OmegaPrefix (rows : Rows) (L : Ord) (r : ℕ) : Prop where
  B_rowTwo : ∀ (i : Fin r) (q : ℕ), rows 2 L (L + offB i.1 q)
  B_unique : ∀ (i : Fin r) (q : ℕ) {u : Ord}, u < L + offB i.1 q →
    (rows 2 u (L + offB i.1 q) ↔ u = L)
  B_no1 : ∀ (i : Fin r) (q : ℕ) {z : Ord}, L + offB i.1 q < z → ¬ rows 1 (L + offB i.1 q) z
  B_shift : ∀ (i : Fin r) (q : ℕ) {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
    (rows 1 (L + offBase i.1 q + a) (L + offBase i.1 q + b) ↔ rows 1 a b) ∧
    (rows 2 (L + offBase i.1 q + a) (L + offBase i.1 q + b) ↔ rows 2 a b)
  M_rowTwo : ∀ (i : Fin r), rows 2 L (L + offM i.1)
  M_unique : ∀ (i : Fin r) {u : Ord}, u < L + offM i.1 → (rows 2 u (L + offM i.1) ↔ u = L)
  M_succ : ∀ (i : Fin r), rows 1 (L + offM i.1) (L + offM i.1 + 1)
  M_no1_above : ∀ (i : Fin r) {z : Ord}, L + offM i.1 + 1 < z → ¬ rows 1 (L + offM i.1) z
  no1_above_base : ∀ {u z : Ord}, L < u → u ≤ L + offBase r 0 → L + offBase r 0 < z → ¬ rows 1 u z
  targets_le_base : ∀ {α : Ord}, 0 < α → α ≤ offBase r 0 → rows 2 L (L + α) →
    (∃ i : Fin r, ∃ q : ℕ, α = offB i.1 q) ∨ (∃ i : Fin r, α = offM i.1)

/-- Prefix of `r` completed `ω`-blocks plus `m` completed trailing core blocks above `L`. -/
private structure CorePrefix (rows : Rows) (L : Ord) (r m : ℕ) : Prop where
  tail_rowTwo : ∀ (q : Fin m), rows 2 L (L + offB r q.1)
  tail_unique : ∀ (q : Fin m) {u : Ord}, u < L + offB r q.1 → (rows 2 u (L + offB r q.1) ↔ u = L)
  tail_no1 : ∀ (q : Fin m) {z : Ord}, L + offB r q.1 < z → ¬ rows 1 (L + offB r q.1) z
  tail_shift : ∀ (q : Fin m) {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
    (rows 1 (L + offBase r q.1 + a) (L + offBase r q.1 + b) ↔ rows 1 a b) ∧
    (rows 2 (L + offBase r q.1 + a) (L + offBase r q.1 + b) ↔ rows 2 a b)
  tail_no_inner2 : ∀ (q : Fin m) {y : Ord}, L + offBase r q.1 < y → y < L + offB r q.1 →
    ¬ rows 2 L y
  no1_above_base : ∀ {u z : Ord}, L < u → u ≤ L + offBase r m → L + offBase r m < z → ¬ rows 1 u z
  targets_le_base : ∀ {α : Ord}, 0 < α → α ≤ offBase r m → rows 2 L (L + α) →
    (∃ i : Fin r, ∃ q : ℕ, α = offB i.1 q) ∨
    (∃ i : Fin r, α = offM i.1) ∨
    (∃ q : Fin m, α = offB r q.1)

private theorem build_stage2 (hR : presents (· ≤ 2) false rows) (k n : ℕ)
    (hL : WallLimit rows (L2 k n))
    (hprev_k : ∀ r < k, ∀ m : ℕ, Stage2 rows r m)
    (hprev_n : ∀ j < n, Stage2 rows k j)
    (hno_p3_below : ∀ {u : Ord}, u < L2 k n → (∀ {z : Ord}, u ≤ z → rows 1 u z) →
      ¬ P3ChainFork rows (k + 1) n u)
    (hno_next_below : ∀ {u : Ord}, u < L2 k n → (∀ {z : Ord}, u ≤ z → rows 1 u z) →
      ¬ P3ChainFork rows (k + 2) 0 u)
    (hno_cof_below : ∀ {y : Ord}, 0 < y → y < L2 k n →
      ¬ (∀ a < y, ∃ x, a < x ∧ x < y ∧ rows 2 x y)) :
    Stage2 rows k n := by
  have hL_rowOne : ∀ {y : Ord}, L2 k n ≤ y → rows 1 (L2 k n) y := fun hy => hL.rowOne_all hR hy
  -- Helper: build `OmegaPrefix rows (L2 k n) r` for all `r ≤ k + 1`
  have build_omega : ∀ r : ℕ, r ≤ k + 1 → OmegaPrefix rows (L2 k n) r := by
    intro r
    induction r with
    | zero =>
      intro _
      exact
        { B_rowTwo := fun i => i.elim0
          B_unique := fun i => i.elim0
          B_no1 := fun i => i.elim0
          B_shift := fun i => i.elim0
          M_rowTwo := fun i => i.elim0
          M_unique := fun i => i.elim0
          M_succ := fun i => i.elim0
          M_no1_above := fun i => i.elim0
          no1_above_base := fun {u _} hLu hu _ => by
            simp only [offBase, add_zero] at hu; exact absurd (hLu.trans_le hu) (lt_irrefl _)
          targets_le_base := fun {α} hα0 hle _ => by
            simp only [offBase] at hle; exact absurd (hα0.trans_le hle) (lt_irrefl _) }
    | succ r ihr =>
      intro hr_le
      have hpr := ihr (Nat.le_of_succ_le hr_le)
      -- Inner induction on `m : ℕ` for the `r`-th `ω`-block
      have build_core : ∀ m : ℕ, CorePrefix rows (L2 k n) r m := by
        intro m
        induction m with
        | zero =>
          exact
            { tail_rowTwo := fun q => q.elim0
              tail_unique := fun q => q.elim0
              tail_no1 := fun q => q.elim0
              tail_shift := fun q => q.elim0
              tail_no_inner2 := fun q => q.elim0
              no1_above_base := hpr.no1_above_base
              targets_le_base := fun hα0 hle h2 => by
                rcases hpr.targets_le_base hα0 hle h2 with h1 | h2'
                · exact Or.inl h1
                · exact Or.inr (Or.inl h2') }
        | succ m ihm =>
          have hstep :
              (∀ {y : Ord}, L2 k n + offBase r m < y → y < L2 k n + offB r m → ¬ rows 2 (L2 k n) y) ∧
              (∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
                (rows 1 (L2 k n + offBase r m + a) (L2 k n + offBase r m + b) ↔ rows 1 a b) ∧
                (rows 2 (L2 k n + offBase r m + a) (L2 k n + offBase r m + b) ↔ rows 2 a b)) ∧
              rows 2 (L2 k n) (L2 k n + offB r m) ∧
              (∀ {u : Ord}, u < L2 k n + offB r m → (rows 2 u (L2 k n + offB r m) ↔ u = L2 k n)) ∧
              (∀ {z : Ord}, L2 k n + offB r m < z → ¬ rows 1 (L2 k n + offB r m) z) ∧
              (∀ {u z : Ord}, L2 k n < u → u ≤ L2 k n + offB r m → L2 k n + offB r m < z → ¬ rows 1 u z) := by
            cases r with
            | zero =>
              have hTm_core : T m + coreBound < L2 k n := by
                have h1 : T m + coreBound = L m + coreBound * ((m + 1 : ℕ) : Ord) := by
                  rw [T_eq_L_add m, add_assoc, ← mul_add_one, ← Nat.cast_succ]
                have h2 : T m + coreBound < L (m + 1) := by
                  rw [← T_mul_omega_eq_L_succ m]
                  have hle : T m + coreBound ≤ T m * 2 := by
                    rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]
                    exact (add_le_add_iff_left (T m)).2 (coreBound_le_T m)
                  exact hle.trans_lt (mul_lt_mul_of_pos_left
                    (by simpa using Ordinal.natCast_lt_omega0 2) (T_pos m))
                have h3 : L (m + 1) < L2 0 0 := by
                  rw [L2_zero, Lω_zero]; exact L_lt_mul_omega_pow_omega (m + 1)
                have h4 : L2 0 0 ≤ L2 k n := by
                  unfold L2
                  apply mul_le_mul_right _ coreBound
                  apply Ordinal.opow_le_opow_right omega0_pos
                  calc ω * ((0 + 1 : ℕ) : Ord) + ((0 : ℕ) : Ord)
                      = ω * ((1 : ℕ) : Ord) := by simp
                    _ ≤ ω * ((k + 1 : ℕ) : Ord) :=
                        mul_le_mul_right (Nat.cast_le.2 (Nat.succ_pos k)) ω
                    _ ≤ ω * ((k + 1 : ℕ) : Ord) + (n : Ord) := le_self_add
                exact (h2.trans h3).trans_le h4
              exact extend_core_block hR hL (L_pos m) (by rw [T_eq_L_add m]; exact le_self_add)
                hTm_core (T_sub_L_eq_offBase m) (T_shiftWall hR m)
                (L_const_and_noCross hR m).1 (L_const_and_noCross hR m).2
                (fun h1 h2 h3 => L_no_rowOne_above_T hR m h1 h2 h3) (L_blockProfile hR m)
                ihm.no1_above_base hpr.B_rowTwo hpr.B_no1 hpr.B_shift
                hpr.M_rowTwo hpr.M_succ hpr.M_no1_above
                ihm.tail_rowTwo ihm.tail_no1 ihm.tail_shift ihm.targets_le_base
            | succ r' =>
              have hr'_lt : r' < k := by omega
              have st := hprev_k r' hr'_lt m
              have hT_core : T2 r' m + coreBound < L2 k n := by
                have h1 : T2 r' m + coreBound < L2 r' (m + 1) := by
                  rw [← T2_mul_omega_eq_L2_succ r' m]
                  have hle : T2 r' m + coreBound ≤ T2 r' m * 2 := by
                    rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]
                    exact (add_le_add_iff_left _).2 (coreBound_le_T2 r' m)
                  exact hle.trans_lt (mul_lt_mul_of_pos_left
                    (by simpa using Ordinal.natCast_lt_omega0 2) (T2_pos r' m))
                have h2 : L2 r' (m + 1) < L2 (r' + 1) 0 := L2_lt_next_k r' (m + 1)
                have h3 : L2 (r' + 1) 0 ≤ L2 k n := by
                  unfold L2
                  apply mul_le_mul_right _ coreBound
                  apply Ordinal.opow_le_opow_right omega0_pos
                  calc ω * (((r' + 1) + 1 : ℕ) : Ord) + ((0 : ℕ) : Ord)
                      = ω * (((r' + 1) + 1 : ℕ) : Ord) := by simp
                    _ ≤ ω * ((k + 1 : ℕ) : Ord) :=
                        mul_le_mul_right (Nat.cast_le.2 (by omega)) ω
                    _ ≤ ω * ((k + 1 : ℕ) : Ord) + (n : Ord) := le_self_add
                exact (h1.trans h2).trans_le h3
              exact extend_core_block hR hL (L2_pos r' m) (L2_lt_T2 r' m).le
                hT_core (T2_sub_L2_eq_offBase r' m) st.wall
                st.L_const_lt st.L_no_rowTwo_crossing st.no_rowOne_above_T (st.blockProfile hR)
                ihm.no1_above_base hpr.B_rowTwo hpr.B_no1 hpr.B_shift
                hpr.M_rowTwo hpr.M_succ hpr.M_no1_above
                ihm.tail_rowTwo ihm.tail_no1 ihm.tail_shift ihm.targets_le_base
          refine
            { tail_rowTwo := fun q => by
                rcases (Nat.lt_succ_iff.1 q.2).lt_or_eq with hlt | hEq
                · exact ihm.tail_rowTwo ⟨q.1, hlt⟩
                · rw [hEq]; exact hstep.2.2.1
              tail_unique := fun q {u} hu => by
                rcases (Nat.lt_succ_iff.1 q.2).lt_or_eq with hlt | hEq
                · exact ihm.tail_unique ⟨q.1, hlt⟩ hu
                · rw [hEq] at hu ⊢; exact hstep.2.2.2.1 hu
              tail_no1 := fun q {z} hz => by
                rcases (Nat.lt_succ_iff.1 q.2).lt_or_eq with hlt | hEq
                · exact ihm.tail_no1 ⟨q.1, hlt⟩ hz
                · rw [hEq] at hz ⊢; exact hstep.2.2.2.2.1 hz
              tail_shift := fun q {_ _} ha hab hb => by
                rcases (Nat.lt_succ_iff.1 q.2).lt_or_eq with hlt | hEq
                · exact ihm.tail_shift ⟨q.1, hlt⟩ ha hab hb
                · rw [hEq]; exact hstep.2.1 ha hab hb
              tail_no_inner2 := fun q {y} h1 h2 => by
                rcases (Nat.lt_succ_iff.1 q.2).lt_or_eq with hlt | hEq
                · exact ihm.tail_no_inner2 ⟨q.1, hlt⟩ h1 h2
                · rw [hEq] at h1 h2; exact hstep.1 h1 h2
              no1_above_base := fun h1 h2 h3 => by
                rw [offBase] at h2 h3; exact hstep.2.2.2.2.2 h1 h2 h3
              targets_le_base := fun {α} hα0 hle h2 => by
                rw [offBase] at hle
                rcases le_or_gt α (offBase r m) with hle' | hgt'
                · rcases ihm.targets_le_base hα0 hle' h2 with h1 | h2' | ⟨q, rfl⟩
                  · exact Or.inl h1
                  · exact Or.inr (Or.inl h2')
                  · exact Or.inr (Or.inr ⟨⟨q.1, Nat.lt_succ_of_lt q.2⟩, rfl⟩)
                · rcases hle.eq_or_lt with rfl | hlt'
                  · exact Or.inr (Or.inr ⟨⟨m, Nat.lt_succ_self m⟩, rfl⟩)
                  · exact absurd h2 (hstep.1 ((add_lt_add_iff_left _).2 hgt') ((add_lt_add_iff_left _).2 hlt')) }
      -- Close the `r`-th `ω`-block at `L2 k n + offM r`
      have hclosed : OmegaBlockClosed rows (L2 k n) (L2 k n + offBase r 0) (L2 k n + offM r)
          (fun m => L2 k n + offB r m) := by
        apply close_omega_block hR (base_m := fun m => L2 k n + offBase r m)
        · exact hL.isLimit
        · exact fun hu hz => hL.no_rowTwo_crossing hu hz
        · exact le_self_add
        · rfl
        · intro m; simp [offBase]
        · intro m; rw [add_assoc, offBase_add_coreBound]
        · intro m₁ m₂ hm; exact (add_lt_add_iff_left _).2 (offB_strictMono_m r hm)
        · intro m; exact (add_lt_add_iff_left _).2 (offB_lt_offM r m)
        · intro x hx
          rcases lt_or_ge x (L2 k n) with hxL | hLx
          · exact ⟨0, hxL.trans (lt_add_of_pos_right _ (offB_pos r 0))⟩
          · have hsub : x - L2 k n < offM r :=
              (add_lt_add_iff_left _).1 (by rwa [Ordinal.add_sub_cancel_of_le hLx])
            obtain ⟨q, hq⟩ := exists_offB_gt_of_lt_offM r hsub
            exact ⟨q, by rw [← Ordinal.add_sub_cancel_of_le hLx]; exact (add_lt_add_iff_left _).2 hq⟩
        · exact fun h1 h2 h3 => hpr.no1_above_base h1 h2 h3
        · intro m; exact (build_core (m + 1)).tail_rowTwo ⟨m, Nat.lt_succ_self m⟩
        · intro m z hz; exact (build_core (m + 1)).tail_no1 ⟨m, Nat.lt_succ_self m⟩ hz
        · intro m a b ha hab hb; exact (build_core (m + 1)).tail_shift ⟨m, Nat.lt_succ_self m⟩ ha hab hb
        · intro m y h1 h2; exact (build_core (m + 1)).tail_no_inner2 ⟨m, Nat.lt_succ_self m⟩ h1 h2
      refine
        { B_rowTwo := fun i q => by
            rcases (Nat.lt_succ_iff.1 i.2).lt_or_eq with hlt | hEq
            · exact hpr.B_rowTwo ⟨i.1, hlt⟩ q
            · rw [hEq]; exact (build_core (q + 1)).tail_rowTwo ⟨q, Nat.lt_succ_self q⟩
          B_unique := fun i q {u} hu => by
            rcases (Nat.lt_succ_iff.1 i.2).lt_or_eq with hlt | hEq
            · exact hpr.B_unique ⟨i.1, hlt⟩ q hu
            · rw [hEq] at hu ⊢; exact (build_core (q + 1)).tail_unique ⟨q, Nat.lt_succ_self q⟩ hu
          B_no1 := fun i q {z} hz => by
            rcases (Nat.lt_succ_iff.1 i.2).lt_or_eq with hlt | hEq
            · exact hpr.B_no1 ⟨i.1, hlt⟩ q hz
            · rw [hEq] at hz ⊢; exact (build_core (q + 1)).tail_no1 ⟨q, Nat.lt_succ_self q⟩ hz
          B_shift := fun i q {_ _} ha hab hb => by
            rcases (Nat.lt_succ_iff.1 i.2).lt_or_eq with hlt | hEq
            · exact hpr.B_shift ⟨i.1, hlt⟩ q ha hab hb
            · rw [hEq]; exact (build_core (q + 1)).tail_shift ⟨q, Nat.lt_succ_self q⟩ ha hab hb
          M_rowTwo := fun i => by
            rcases (Nat.lt_succ_iff.1 i.2).lt_or_eq with hlt | hEq
            · exact hpr.M_rowTwo ⟨i.1, hlt⟩
            · rw [hEq]; exact hclosed.M_rowTwo
          M_unique := fun i {u} hu => by
            rcases (Nat.lt_succ_iff.1 i.2).lt_or_eq with hlt | hEq
            · exact hpr.M_unique ⟨i.1, hlt⟩ hu
            · rw [hEq] at hu ⊢; exact hclosed.M_unique hu
          M_succ := fun i => by
            rcases (Nat.lt_succ_iff.1 i.2).lt_or_eq with hlt | hEq
            · exact hpr.M_succ ⟨i.1, hlt⟩
            · rw [hEq]; exact hclosed.M_rowOne_succ
          M_no1_above := fun i {z} hz => by
            rcases (Nat.lt_succ_iff.1 i.2).lt_or_eq with hlt | hEq
            · exact hpr.M_no1_above ⟨i.1, hlt⟩ hz
            · rw [hEq] at hz ⊢; exact hclosed.M_no_rowOne_above hz
          no1_above_base := fun {u z} hLu hu hz => by
            change u ≤ L2 k n + (offM r + 1) at hu
            change L2 k n + (offM r + 1) < z at hz
            rw [← add_assoc] at hu hz
            exact hclosed.no_rowOne_above_M1 hLu hu hz
          targets_le_base := fun {α} hα0 hle h2 => by
            change α ≤ offM r + 1 at hle
            have hlt : L2 k n < L2 k n + α := lt_add_of_pos_right _ hα0
            have hle' : L2 k n + α ≤ (L2 k n + offM r) + 1 := by
              rw [add_assoc]; exact (add_le_add_iff_left _).2 hle
            rcases (hclosed.targets_le_M1 hlt hle').1 h2 with ⟨hleb, h2b⟩ | ⟨q, hEq⟩ | hEq
            · have hα_le : α ≤ offBase r 0 := (add_le_add_iff_left _).1 hleb
              rcases hpr.targets_le_base hα0 hα_le h2b with ⟨i, q, rfl⟩ | ⟨i, rfl⟩
              · exact Or.inl ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, q, rfl⟩
              · exact Or.inr ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, rfl⟩
            · exact Or.inl ⟨⟨r, Nat.lt_succ_self r⟩, q, add_left_cancel hEq⟩
            · exact Or.inr ⟨⟨r, Nat.lt_succ_self r⟩, add_left_cancel hEq⟩ }
  have hOm := build_omega (k + 1) le_rfl
  -- Now build the `n` post-`P₃` blocks by induction on `j ≤ n`
  have build_post : ∀ j : ℕ, j ≤ n → CorePrefix rows (L2 k n) (k + 1) j := by
    intro j
    induction j with
    | zero =>
      intro _
      exact
        { tail_rowTwo := fun q => q.elim0
          tail_unique := fun q => q.elim0
          tail_no1 := fun q => q.elim0
          tail_shift := fun q => q.elim0
          tail_no_inner2 := fun q => q.elim0
          no1_above_base := hOm.no1_above_base
          targets_le_base := fun hα0 hle h2 => by
            rcases hOm.targets_le_base hα0 hle h2 with h1 | h2'
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2') }
    | succ j ihj =>
      intro hj_le
      have hj_lt : j < n := hj_le
      have hpj := ihj (Nat.le_of_succ_le hj_le)
      have st := hprev_n j hj_lt
      have hT_core : T2 k j + coreBound < L2 k n := by
        have h1 : T2 k j + coreBound < L2 k (j + 1) := by
          rw [← T2_mul_omega_eq_L2_succ k j]
          have hle : T2 k j + coreBound ≤ T2 k j * 2 := by
            rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]
            exact (add_le_add_iff_left _).2 (coreBound_le_T2 k j)
          exact hle.trans_lt (mul_lt_mul_of_pos_left
            (by simpa using Ordinal.natCast_lt_omega0 2) (T2_pos k j))
        exact h1.trans_le ((L2_strictMono_n k).monotone hj_le)
      have hstep := extend_core_block hR hL (L2_pos k j) (L2_lt_T2 k j).le
        hT_core (T2_sub_L2_eq_offBase k j) st.wall
        st.L_const_lt st.L_no_rowTwo_crossing st.no_rowOne_above_T (st.blockProfile hR)
        hpj.no1_above_base hOm.B_rowTwo hOm.B_no1 hOm.B_shift
        hOm.M_rowTwo hOm.M_succ hOm.M_no1_above
        hpj.tail_rowTwo hpj.tail_no1 hpj.tail_shift hpj.targets_le_base
      refine
        { tail_rowTwo := fun q => by
            rcases (Nat.lt_succ_iff.1 q.2).lt_or_eq with hlt | hEq
            · exact hpj.tail_rowTwo ⟨q.1, hlt⟩
            · rw [hEq]; exact hstep.2.2.1
          tail_unique := fun q {u} hu => by
            rcases (Nat.lt_succ_iff.1 q.2).lt_or_eq with hlt | hEq
            · exact hpj.tail_unique ⟨q.1, hlt⟩ hu
            · rw [hEq] at hu ⊢; exact hstep.2.2.2.1 hu
          tail_no1 := fun q {z} hz => by
            rcases (Nat.lt_succ_iff.1 q.2).lt_or_eq with hlt | hEq
            · exact hpj.tail_no1 ⟨q.1, hlt⟩ hz
            · rw [hEq] at hz ⊢; exact hstep.2.2.2.2.1 hz
          tail_shift := fun q {_ _} ha hab hb => by
            rcases (Nat.lt_succ_iff.1 q.2).lt_or_eq with hlt | hEq
            · exact hpj.tail_shift ⟨q.1, hlt⟩ ha hab hb
            · rw [hEq]; exact hstep.2.1 ha hab hb
          tail_no_inner2 := fun q {y} h1 h2 => by
            rcases (Nat.lt_succ_iff.1 q.2).lt_or_eq with hlt | hEq
            · exact hpj.tail_no_inner2 ⟨q.1, hlt⟩ h1 h2
            · rw [hEq] at h1 h2; exact hstep.1 h1 h2
          no1_above_base := fun h1 h2 h3 => hstep.2.2.2.2.2 h1 h2 h3
          targets_le_base := fun {α} hα0 hle h2 => by
            change α ≤ offB (k + 1) j at hle
            rcases le_or_gt α (offBase (k + 1) j) with hle' | hgt'
            · rcases hpj.targets_le_base hα0 hle' h2 with h1 | h2' | ⟨q, rfl⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2')
              · exact Or.inr (Or.inr ⟨⟨q.1, Nat.lt_succ_of_lt q.2⟩, rfl⟩)
            · rcases hle.eq_or_lt with rfl | hlt'
              · exact Or.inr (Or.inr ⟨⟨j, Nat.lt_succ_self j⟩, rfl⟩)
              · exact absurd h2 (hstep.1 ((add_lt_add_iff_left _).2 hgt') ((add_lt_add_iff_left _).2 hlt')) }
  have hPost := build_post n le_rfl
  -- Global `<₂`-target classification for `L2 k n`
  have hno2_above_T : ∀ {z : Ord}, T2 k n < z → ¬ rows 2 (L2 k n) z := fun {z} hz h2 => by
    have h1L : rows 1 (L2 k n) z := hL_rowOne ((L2_lt_T2 k n).trans hz).le
    have hms : ∀ i : Fin (k + 1),
        L2 k n < M2 k n i.1 ∧ M2 k n i.1 < M2 k n i.1 + 1 ∧
        rows 2 (L2 k n) (M2 k n i.1) ∧ rows 1 (M2 k n i.1) (M2 k n i.1 + 1) := fun i =>
      ⟨L2_lt_M2 k n i.1, lt_add_one _, hOm.M_rowTwo i, hOm.M_succ i⟩
    have hord : ∀ i j : Fin (k + 1), i < j → M2 k n i.1 + 1 < M2 k n j.1 := fun i j hij => by
      have h1 : M2 k n i.1 + 1 < M2 k n (i.1 + 1) := by
        have hlt : M2 k n i.1 + 1 ≤ Bbase2 k n (i.1 + 1) 0 := le_rfl
        exact hlt.trans_lt ((Bbase2_add_coreBound k n (i.1 + 1) 0 ▸ lt_add_of_pos_right _ coreBound_pos).trans
          (B2_lt_M2 k n (i.1 + 1) 0))
      exact h1.trans_le ((M2_strictMono k n).monotone hij)
    have hg_mono : StrictMono (fun j : Fin n => P2 k n (j.1 + 1)) := fun j₁ j₂ hj =>
      P2_strictMono k n (Nat.succ_lt_succ hj)
    have hg : ∀ j : Fin n,
        L2 k n < P2 k n (j.1 + 1) ∧
        (∀ i : Fin (k + 1), M2 k n i.1 + 1 < P2 k n (j.1 + 1)) ∧
        rows 2 (L2 k n) (P2 k n (j.1 + 1)) := fun j =>
      ⟨(L2_lt_M2 k n k).trans (M2_lt_P2 k n (j.1 + 1)),
       fun i => by
         have h1 : M2 k n i.1 + 1 ≤ P2 k n 0 :=
           Order.add_one_le_iff.2 ((M2_strictMono k n |>.monotone (Nat.le_of_lt_succ i.2)).trans_lt (M2_lt_P2 k n 0))
         exact h1.trans_lt (P2_strictMono k n (Nat.succ_pos j.1)),
       hPost.tail_rowTwo j⟩
    have hs_lt : ∀ i : Fin (k + 1), M2 k n i.1 + 1 < z := fun i => by
      have h1 : M2 k n i.1 + 1 ≤ P2 k n 0 :=
        Order.add_one_le_iff.2 ((M2_strictMono k n |>.monotone (Nat.le_of_lt_succ i.2)).trans_lt (M2_lt_P2 k n 0))
      exact (h1.trans ((P2_strictMono k n).monotone (Nat.zero_le n))).trans_lt hz
    have hg_lt : ∀ j : Fin n, P2 k n (j.1 + 1) < z := fun j =>
      ((P2_strictMono k n).monotone (Nat.succ_le_of_lt j.2)).trans_lt hz
    obtain ⟨u, huL, h1uL, hfork⟩ := reflect_p3ChainFork hR h2 h1L
      (fun i => M2 k n i.1) (fun i => M2 k n i.1 + 1) (fun j => P2 k n (j.1 + 1))
      hms hord hg_mono hg ((L2_lt_T2 k n).trans hz) hs_lt hg_lt
    have h1u_all : ∀ {w : Ord}, u ≤ w → rows 1 u w := fun {w} huw => by
      rcases le_or_gt w (L2 k n) with hwL | hLw
      · exact rows1_between hR huw hwL h1uL
      · exact RnKappaIndex.rows1_trans hR h1uL (hL_rowOne hLw.le)
    exact hno_p3_below huL h1u_all hfork
  have hL_targets_iff : ∀ {y : Ord}, L2 k n < y →
      (rows 2 (L2 k n) y ↔
        (∃ i : Fin (k + 1), ∃ m : ℕ, y = B2 k n i.1 m) ∨
        (∃ i : Fin (k + 1), y = M2 k n i.1) ∨
        (∃ j : Fin n, y = P2 k n (j.1 + 1))) := fun {y} hy => by
    constructor
    · intro h2y
      have hy_le : y ≤ T2 k n := by
        by_contra hgt
        exact hno2_above_T (not_le.1 hgt) h2y
      let α := y - L2 k n
      have hy_eq : L2 k n + α = y := Ordinal.add_sub_cancel_of_le hy.le
      have hα0 : 0 < α := (add_lt_add_iff_left _).1 (by rw [add_zero, hy_eq]; exact hy)
      have hα_le : α ≤ offBase (k + 1) n := (add_le_add_iff_left (L2 k n)).1
        (by rw [hy_eq, L2_add_offBase_post]; exact hy_le)
      rcases hPost.targets_le_base hα0 hα_le (hy_eq.symm ▸ h2y) with
        ⟨i, m, hEq⟩ | ⟨i, hEq⟩ | ⟨j, hEq⟩
      · exact Or.inl ⟨i, m, by rw [← hy_eq, hEq]; rfl⟩
      · exact Or.inr (Or.inl ⟨i, by rw [← hy_eq, hEq]; rfl⟩)
      · exact Or.inr (Or.inr ⟨j, by rw [← hy_eq, hEq]; rfl⟩)
    · rintro (⟨i, m, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact hOm.B_rowTwo i m
      · exact hOm.M_rowTwo i
      · exact hPost.tail_rowTwo j
  -- No `<₁` from `(L2 k n, T2 k n]` to `> T2 k n`
  have hno1_above_T : ∀ {u z : Ord}, L2 k n < u → u ≤ T2 k n → T2 k n < z → ¬ rows 1 u z := by
    intro u z hLu huT hTz
    rw [T2, ← L2_add_offBase_post k n n] at huT hTz
    exact hPost.no1_above_base hLu huT hTz
  -- Global `ShiftWall` at `T2 k n`
  have hwall : ShiftWall rows (T2 k n) := fun u hu => by
    rcases lt_trichotomy u (L2 k n) with huL | rfl | hLu
    · exact ⟨fun p q hp hq =>
        hL.const_lt huL ((L2_lt_T2 k n).trans hp).le ((L2_lt_T2 k n).trans hq).le,
        fun z hz => hL.no_rowTwo_crossing huL ((L2_lt_T2 k n).trans hz).le⟩
    · exact ⟨fun p q hp hq =>
        iff_of_true (hL_rowOne ((L2_lt_T2 k n).trans hp).le) (hL_rowOne ((L2_lt_T2 k n).trans hq).le),
        fun z hz => hno2_above_T hz⟩
    · exact ⟨fun p q hp hq => iff_of_false (hno1_above_T hLu hu hp) (hno1_above_T hLu hu hq),
        fun z hz h2 => hno1_above_T hLu hu hz (rows2_rows1 hR h2)⟩
  -- `no_p3ChainFork` and `no_next_p3Chain` for `u ≤ T2 k n`
  have hno_p3_at_L : ¬ P3ChainFork rows (k + 1) (n + 1) (L2 k n) := by
    rintro ⟨mf, sf, hms, hord, g, hg_mono, hg⟩
    have hm_idx : ∀ i : Fin (k + 1), ∃ r : Fin (k + 1), mf i = M2 k n r.1 := fun i => by
      rcases (hL_targets_iff (hms i).1).1 (hms i).2.2.1 with ⟨r, m, hEq⟩ | ⟨r, hEq⟩ | ⟨j, hEq⟩
      · have h1 := (hms i).2.2.2; have hlt := (hms i).2.1; rw [hEq] at h1 hlt
        exact absurd h1 (hOm.B_no1 r m hlt)
      · exact ⟨r, hEq⟩
      · have h1 := (hms i).2.2.2; have hlt := (hms i).2.1; rw [hEq] at h1 hlt
        exact absurd h1 (hPost.tail_no1 j hlt)
    choose fM hfM using hm_idx
    have hfM_mono : StrictMono fM := fun i₁ i₂ hi => by
      have hlt : M2 k n (fM i₁).1 < M2 k n (fM i₂).1 := by
        rw [← hfM i₁, ← hfM i₂]; exact (hms i₁).2.1.trans (hord i₁ i₂ hi)
      exact (M2_strictMono k n).lt_iff_lt.1 hlt
    have hfM_last : fM (Fin.last k) = Fin.last k := strictMono_fin_id hfM_mono (Fin.last k)
    have hm_last : mf (Fin.last k) = M2 k n k := by rw [hfM, hfM_last]; rfl
    have hg_idx : ∀ r : Fin (n + 1), ∃ j : Fin n, g r = P2 k n (j.1 + 1) := fun r => by
      have hgt : M2 k n k < g r := by
        rw [← hm_last]; exact (hms (Fin.last k)).2.1.trans ((hg r).2.1 (Fin.last k))
      rcases (hL_targets_iff (hg r).1).1 (hg r).2.2 with ⟨i, m, hEq⟩ | ⟨i, hEq⟩ | ⟨j, hEq⟩
      · rw [hEq] at hgt
        have hle : B2 k n i.1 m < M2 k n k :=
          (B2_lt_M2 k n i.1 m).trans_le ((M2_strictMono k n).monotone (Nat.le_of_lt_succ i.2))
        exact absurd hgt hle.not_gt
      · rw [hEq] at hgt
        have hle : M2 k n i.1 ≤ M2 k n k := (M2_strictMono k n).monotone (Nat.le_of_lt_succ i.2)
        exact absurd hgt hle.not_gt
      · exact ⟨j, hEq⟩
    choose fG hfG using hg_idx
    have hfG_inj : Function.Injective fG := fun r₁ r₂ hEq =>
      hg_mono.injective (by rw [hfG r₁, hfG r₂, hEq])
    have hcard := Fintype.card_le_of_injective fG hfG_inj
    simp at hcard
  have hno_next_at_L : ¬ P3ChainFork rows (k + 2) 0 (L2 k n) := by
    rintro ⟨mf, sf, hms, hord, _, _, _⟩
    have hm_idx : ∀ i : Fin (k + 2), ∃ r : Fin (k + 1), mf i = M2 k n r.1 := fun i => by
      rcases (hL_targets_iff (hms i).1).1 (hms i).2.2.1 with ⟨r, m, hEq⟩ | ⟨r, hEq⟩ | ⟨j, hEq⟩
      · have h1 := (hms i).2.2.2; have hlt := (hms i).2.1; rw [hEq] at h1 hlt
        exact absurd h1 (hOm.B_no1 r m hlt)
      · exact ⟨r, hEq⟩
      · have h1 := (hms i).2.2.2; have hlt := (hms i).2.1; rw [hEq] at h1 hlt
        exact absurd h1 (hPost.tail_no1 j hlt)
    choose fM hfM using hm_idx
    have hfM_inj : Function.Injective fM := fun i₁ i₂ hEq => by
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · have h1 : mf i₁ < mf i₂ := (hms i₁).2.1.trans (hord i₁ i₂ hlt)
        rw [hfM i₁, hfM i₂, hEq] at h1; exact absurd h1 (lt_irrefl _)
      · rfl
      · have h1 : mf i₂ < mf i₁ := (hms i₂).2.1.trans (hord i₂ i₁ hgt)
        rw [hfM i₁, hfM i₂, hEq] at h1; exact absurd h1 (lt_irrefl _)
    have hcard := Fintype.card_le_of_injective fM hfM_inj
    simp at hcard
  -- `no_cofinal_rowTwo` for `0 < y ≤ T2 k n`
  have hno_cof : ∀ {y : Ord}, 0 < y → y ≤ T2 k n →
      ¬ (∀ a < y, ∃ x, a < x ∧ x < y ∧ rows 2 x y) := fun {y} hy0 hyT hcof => by
    rcases lt_trichotomy y (L2 k n) with hyL | rfl | hLy
    · exact hno_cof_below hy0 hyL hcof
    · obtain ⟨x, _, hxL, h2⟩ := hcof 0 (L2_pos k n)
      exact hL.no_rowTwo_crossing hxL le_rfl h2
    · let α := y - L2 k n
      have hy_eq : L2 k n + α = y := Ordinal.add_sub_cancel_of_le hLy.le
      have hα0 : 0 < α := (add_lt_add_iff_left _).1 (by rw [add_zero, hy_eq]; exact hLy)
      have hα_lt : α < offB (k + 1) n := (add_lt_add_iff_left (L2 k n)).1
        (by rw [hy_eq]; exact hyT.trans_lt (by rw [T2, ← L2_add_offBase_post]; exact (add_lt_add_iff_left _).2 (offBase_lt_offB (k + 1) n)))
      have hinner_cof : ∀ (base : Ord), base < y → y < base + coreBound →
          (∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
            (rows 1 (base + a) (base + b) ↔ rows 1 a b) ∧
            (rows 2 (base + a) (base + b) ↔ rows 2 a b)) → False := by
        intro base hby hyt hsh
        let y' := y - base
        have hyb : base + y' = y := Ordinal.add_sub_cancel_of_le hby.le
        have hy'0 : 0 < y' := (add_lt_add_iff_left base).1 (by rw [add_zero, hyb]; exact hby)
        have hy'lt : y' < coreBound := (add_lt_add_iff_left base).1 (by rwa [hyb])
        refine (stage2_zero hR 0).no_cofinal_rowTwo hy'0
          (hy'lt.le.trans (coreBound_le_T2 0 0)) fun a' ha' => ?_
        obtain ⟨x, hax, hxy, h2⟩ := hcof (base + a') (by rw [← hyb]; exact (add_lt_add_iff_left base).2 ha')
        have hbx : base < x := lt_of_le_of_lt le_self_add hax
        let x' := x - base
        have hxb : base + x' = x := Ordinal.add_sub_cancel_of_le hbx.le
        have hx'0 : 0 < x' := (add_lt_add_iff_left base).1 (by rw [add_zero, hxb]; exact hbx)
        have ha'x' : a' < x' := (add_lt_add_iff_left base).1 (by rw [hxb]; exact hax)
        have hx'y' : x' < y' := (add_lt_add_iff_left base).1 (by rw [hxb, hyb]; exact hxy)
        exact ⟨x', ha'x', hx'y', (hsh hx'0 hx'y'.le hy'lt).2.1 (by rwa [hxb, hyb])⟩
      rcases classify_lt_offB (k + 1) n hα_lt with
        h0 | ⟨i, hEq⟩ | ⟨i, hEq⟩ | ⟨i, q, hEq⟩ | ⟨q, hEq⟩ | ⟨i, q, hlo, hhi⟩ | ⟨q, hlo, hhi⟩
      · exact hα0.ne' h0
      · rw [hEq] at hy_eq; rw [← hy_eq] at hcof
        obtain ⟨x, hLx, hxM, h2⟩ := hcof (L2 k n) (lt_add_of_pos_right _ (offM_pos i.1))
        exact hLx.ne' ((hOm.M_unique i hxM).1 h2)
      · rw [hEq, ← add_assoc] at hy_eq; rw [← hy_eq] at hcof
        obtain ⟨x, h1, h2, _⟩ := hcof (L2 k n + offM i.1) (lt_add_one _)
        exact h1.not_ge (Order.lt_add_one_iff.1 h2)
      · rw [hEq] at hy_eq; rw [← hy_eq] at hcof
        obtain ⟨x, hLx, hxB, h2⟩ := hcof (L2 k n) (lt_add_of_pos_right _ (offB_pos i.1 q))
        exact hLx.ne' ((hOm.B_unique i q hxB).1 h2)
      · rw [hEq] at hy_eq; rw [← hy_eq] at hcof
        obtain ⟨x, hLx, hxB, h2⟩ := hcof (L2 k n) (lt_add_of_pos_right _ (offB_pos (k + 1) q.1))
        exact hLx.ne' ((hPost.tail_unique q hxB).1 h2)
      · exact hinner_cof (L2 k n + offBase i.1 q)
          (by rw [← hy_eq]; exact (add_lt_add_iff_left _).2 hlo)
          (by rw [← hy_eq, add_assoc, offBase_add_coreBound]; exact (add_lt_add_iff_left _).2 hhi)
          (fun ha hab hb => hOm.B_shift i q ha hab hb)
      · rcases (Nat.lt_succ_iff.1 q.2).lt_or_eq with hlt | hEq
        · exact hinner_cof (L2 k n + offBase (k + 1) q.1)
            (by rw [← hy_eq]; exact (add_lt_add_iff_left _).2 hlo)
            (by rw [← hy_eq, add_assoc, offBase_add_coreBound]; exact (add_lt_add_iff_left _).2 hhi)
            (fun ha hab hb => hPost.tail_shift ⟨q.1, hlt⟩ ha hab hb)
        · rw [hEq] at hlo
          have hT_lt : T2 k n < y := by
            rw [← hy_eq, T2, ← L2_add_offBase_post]; exact (add_lt_add_iff_left _).2 hlo
          exact hT_lt.not_ge hyT
  refine
    { L_rowOne := hL_rowOne
      L_const_lt := fun hu hp hq => hL.const_lt hu hp hq
      L_no_rowTwo_crossing := fun hu hz => hL.no_rowTwo_crossing hu hz
      B_rowTwo := fun i m => hOm.B_rowTwo i m
      B_unique := fun i m {_} hu => hOm.B_unique i m hu
      B_no_rowOne := fun i m {_} hz => hOm.B_no1 i m hz
      B_shift := fun i m {_ _} ha hab hb => by rw [← L2_add_offBase]; exact hOm.B_shift i m ha hab hb
      M_rowTwo := fun i => hOm.M_rowTwo i
      M_unique := fun i {_} hu => hOm.M_unique i hu
      M_rowOne_succ := fun i => hOm.M_succ i
      M_no_rowOne_above := fun i {_} hz => hOm.M_no1_above i hz
      P_rowTwo := fun j => hPost.tail_rowTwo j
      P_unique := fun j {_} hu => hPost.tail_unique j hu
      P_no_rowOne := fun j {_} hz => hPost.tail_no1 j hz
      P_shift := fun j {_ _} ha hab hb => by
        rw [← L2_add_offBase_post]; exact hPost.tail_shift j ha hab hb
      L_targets_iff := hL_targets_iff
      no_rowOne_above_T := hno1_above_T
      wall := hwall
      no_p3ChainFork := fun {u} hu h1 hfork => by
        rcases lt_trichotomy u (L2 k n) with huL | rfl | hLu
        · exact hno_p3_below huL h1 (P3ChainFork.mono_n (Nat.le_succ n) hfork)
        · exact hno_p3_at_L hfork
        · exact hno1_above_T hLu hu (lt_add_one _) (h1 (hu.trans (lt_add_one _).le))
      no_next_p3Chain := fun {u} hu h1 hfork => by
        rcases lt_trichotomy u (L2 k n) with huL | rfl | hLu
        · exact hno_next_below huL h1 hfork
        · exact hno_next_at_L hfork
        · exact hno1_above_T hLu hu (lt_add_one _) (h1 (hu.trans (lt_add_one _).le))
      no_cofinal_rowTwo := hno_cof }

/-- Master nested induction: `Stage2 rows k n` holds for all `k, n : ℕ` unconditionally in
pure `R₂`. -/
private theorem stage2_all_aux (hR : presents (· ≤ 2) false rows) :
    ∀ k : ℕ, ∀ r ≤ k, ∀ n : ℕ, Stage2 rows r n
  | 0 => fun r hr n => by
    have hre : r = 0 := Nat.le_zero.1 hr
    subst hre; exact stage2_zero hR n
  | k + 1 => fun r hr => by
    have ihk := stage2_all_aux hR k
    rcases (Nat.le_iff_lt_or_eq.1 hr) with hlt | rfl
    · exact ihk r (Nat.le_of_lt_succ hlt)
    · have build_row : ∀ n : ℕ, ∀ j ≤ n, Stage2 rows (k + 1) j := by
        intro n
        induction n with
        | zero =>
          intro j hj
          have hje : j = 0 := Nat.le_zero.1 hj
          subst hje
          have hWL : WallLimit rows (L2 (k + 1) 0) :=
            WallLimit.of_iSup (L2_pos (k + 1) 0) (fun m => T2 k m)
              (fun m => (ihk k le_rfl m).wall) (fun m => coreBound_le_T2 k m)
              (fun m => by
                have h1 : T2 k m * 2 < L2 k (m + 1) := by
                  rw [← T2_mul_omega_eq_L2_succ k m]
                  exact mul_lt_mul_of_pos_left
                    (by simpa using Ordinal.natCast_lt_omega0 2) (T2_pos k m)
                exact h1.trans (L2_lt_next_k k (m + 1)))
              (fun x hx => exists_T2_gt_of_lt_next_k k hx)
          exact build_stage2 hR (k + 1) 0 hWL
            (fun r' hr' m => ihk r' (Nat.le_of_lt_succ hr') m)
            (fun j' hj' => absurd hj' (Nat.not_lt_zero _))
            (fun {u} hu h1 => by
              obtain ⟨m, hm⟩ := exists_T2_gt_of_lt_next_k k hu
              exact (ihk k le_rfl m).no_next_p3Chain hm.le h1)
            (fun {u} hu h1 hfork => by
              obtain ⟨m, hm⟩ := exists_T2_gt_of_lt_next_k k hu
              exact (ihk k le_rfl m).no_next_p3Chain hm.le h1
                (P3ChainFork.mono_k (Nat.le_succ (k + 2)) hfork))
            (fun {y} hy0 hy => by
              obtain ⟨m, hm⟩ := exists_T2_gt_of_lt_next_k k hy
              exact (ihk k le_rfl m).no_cofinal_rowTwo hy0 hm.le)
        | succ n ihn =>
          intro j hj
          rcases (Nat.le_iff_lt_or_eq.1 hj) with hlt | rfl
          · exact ihn j (Nat.le_of_lt_succ hlt)
          · have st_prev := ihn n le_rfl
            have hWL : WallLimit rows (L2 (k + 1) (n + 1)) := by
              rw [← T2_mul_omega_eq_L2_succ (k + 1) n]
              exact WallLimit.of_mul_omega hR st_prev.wall (coreBound_le_T2 (k + 1) n)
            exact build_stage2 hR (k + 1) (n + 1) hWL
              (fun r' hr' m => ihk r' (Nat.le_of_lt_succ hr') m)
              (fun j' hj' => ihn j' (Nat.le_of_lt_succ hj'))
              (fun {u} hu h1 => by
                rw [← T2_mul_omega_eq_L2_succ (k + 1) n] at hu
                exact no_p3ChainFork_lt_mul_omega hR st_prev.wall st_prev.no_p3ChainFork hu h1)
              (fun {u} hu h1 => by
                rw [← T2_mul_omega_eq_L2_succ (k + 1) n] at hu
                exact no_p3ChainFork_lt_mul_omega hR st_prev.wall st_prev.no_next_p3Chain hu h1)
              (fun {y} hy0 hy => by
                rw [← T2_mul_omega_eq_L2_succ (k + 1) n] at hy
                exact no_cofinal_rowTwo_lt_mul_omega hR st_prev.wall st_prev.no_cofinal_rowTwo hy0 hy)
      exact fun n => build_row n n le_rfl

private theorem stage2_all (hR : presents (· ≤ 2) false rows) (k n : ℕ) :
    Stage2 rows k n :=
  stage2_all_aux hR k k le_rfl n

/-! ### 3. Public Pure-`R₂` API & Pure-`R₃` Transfer through `coreBound * ω ^ (ω ^ 2)` -/

/-- Every ordinal `y ≥ L2 k n` satisfies `rows 1 (L2 k n) y` in any pure-`R₂` presentation. -/
theorem L2_rowOne_all (hR : presents (· ≤ 2) false rows) (k n : ℕ) {y : Ord} (hy : L2 k n ≤ y) :
    rows 1 (L2 k n) y :=
  (stage2_all hR k n).L_rowOne hy

/-- Every `<₁`-isolated block target `B2 k n i m` (`i < k + 1`, `m : ℕ`) is `<₂`-above `L2 k n`. -/
theorem L2_rowTwo_B2 (hR : presents (· ≤ 2) false rows) (k n : ℕ) (i : Fin (k + 1)) (m : ℕ) :
    rows 2 (L2 k n) (B2 k n i.1 m) :=
  (stage2_all hR k n).B_rowTwo i m

/-- `L2 k n` is the unique strict `<₂`-predecessor of `B2 k n i m`. -/
theorem B2_unique_pred (hR : presents (· ≤ 2) false rows) (k n : ℕ) (i : Fin (k + 1)) (m : ℕ)
    {u : Ord} (hu : u < B2 k n i.1 m) :
    rows 2 u (B2 k n i.1 m) ↔ u = L2 k n :=
  (stage2_all hR k n).B_unique i m hu

/-- Every `B2 k n i m` is `<₁`-isolated above itself. -/
theorem B2_not_rowOne (hR : presents (· ≤ 2) false rows) (k n : ℕ) (i : Fin (k + 1)) (m : ℕ)
    {z : Ord} (hz : B2 k n i.1 m < z) : ¬ rows 1 (B2 k n i.1 m) z :=
  (stage2_all hR k n).B_no_rowOne i m hz

/-- Each `coreBound`-block `[Bbase2 k n i m, B2 k n i m)` is shift-isomorphic to `[0, coreBound)`. -/
theorem B2_block_shift (hR : presents (· ≤ 2) false rows) (k n : ℕ) (i : Fin (k + 1)) (m : ℕ)
    {a b : Ord} (ha : 0 < a) (hab : a ≤ b) (hb : b < coreBound) :
    (rows 1 (Bbase2 k n i.1 m + a) (Bbase2 k n i.1 m + b) ↔ rows 1 a b) ∧
    (rows 2 (Bbase2 k n i.1 m + a) (Bbase2 k n i.1 m + b) ↔ rows 2 a b) :=
  (stage2_all hR k n).B_shift i m ha hab hb

/-- Every limit target `M2 k n i` (`i < k + 1`) is `<₂`-above `L2 k n`. -/
theorem L2_rowTwo_M2 (hR : presents (· ≤ 2) false rows) (k n : ℕ) (i : Fin (k + 1)) :
    rows 2 (L2 k n) (M2 k n i.1) :=
  (stage2_all hR k n).M_rowTwo i

/-- `L2 k n` is the unique strict `<₂`-predecessor of `M2 k n i`. -/
theorem M2_unique_pred (hR : presents (· ≤ 2) false rows) (k n : ℕ) (i : Fin (k + 1))
    {u : Ord} (hu : u < M2 k n i.1) :
    rows 2 u (M2 k n i.1) ↔ u = L2 k n :=
  (stage2_all hR k n).M_unique i hu

/-- Every limit target `M2 k n i` (`i < k + 1`) has `<₁`-reach to `M2 k n i + 1` (the `P₃` witness). -/
theorem M2_rowOne_succ (hR : presents (· ≤ 2) false rows) (k n : ℕ) (i : Fin (k + 1)) :
    rows 1 (M2 k n i.1) (M2 k n i.1 + 1) :=
  (stage2_all hR k n).M_rowOne_succ i

/-- Sharpness of `<₁`-reach at `M2 k n i`: no `z > M2 k n i + 1` satisfies `rows 1 (M2 k n i) z`. -/
theorem M2_not_rowOne_above_succ (hR : presents (· ≤ 2) false rows) (k n : ℕ) (i : Fin (k + 1))
    {z : Ord} (hz : M2 k n i.1 + 1 < z) : ¬ rows 1 (M2 k n i.1) z :=
  (stage2_all hR k n).M_no_rowOne_above i hz

/-- Every post-`P₃` reentry target `P2 k n (j + 1)` (`j < n`) is `<₂`-above `L2 k n`. -/
theorem L2_rowTwo_P2 (hR : presents (· ≤ 2) false rows) (k n : ℕ) (j : Fin n) :
    rows 2 (L2 k n) (P2 k n (j.1 + 1)) :=
  (stage2_all hR k n).P_rowTwo j

/-- `L2 k n` is the unique strict `<₂`-predecessor of `P2 k n (j + 1)`. -/
theorem P2_unique_pred (hR : presents (· ≤ 2) false rows) (k n : ℕ) (j : Fin n)
    {u : Ord} (hu : u < P2 k n (j.1 + 1)) :
    rows 2 u (P2 k n (j.1 + 1)) ↔ u = L2 k n :=
  (stage2_all hR k n).P_unique j hu

/-- Every `P2 k n (j + 1)` is `<₁`-isolated above itself. -/
theorem P2_not_rowOne (hR : presents (· ≤ 2) false rows) (k n : ℕ) (j : Fin n)
    {z : Ord} (hz : P2 k n (j.1 + 1) < z) : ¬ rows 1 (P2 k n (j.1 + 1)) z :=
  (stage2_all hR k n).P_no_rowOne j hz

/-- Each post-`P₃` `coreBound`-block `[P2 k n j, P2 k n (j + 1))` is shift-isomorphic to `[0, coreBound)`. -/
theorem P2_block_shift (hR : presents (· ≤ 2) false rows) (k n : ℕ) (j : Fin n)
    {a b : Ord} (ha : 0 < a) (hab : a ≤ b) (hb : b < coreBound) :
    (rows 1 (P2 k n j.1 + a) (P2 k n j.1 + b) ↔ rows 1 a b) ∧
    (rows 2 (P2 k n j.1 + a) (P2 k n j.1 + b) ↔ rows 2 a b) :=
  (stage2_all hR k n).P_shift j ha hab hb

/-- Complete classification of strict `<₂`-targets of `L2 k n` in any pure-`R₂` presentation. -/
theorem L2_rowTwo_targets_iff (hR : presents (· ≤ 2) false rows) (k n : ℕ) {y : Ord}
    (hy : L2 k n < y) :
    rows 2 (L2 k n) y ↔
      (∃ i : Fin (k + 1), ∃ m : ℕ, y = B2 k n i.1 m) ∨
      (∃ i : Fin (k + 1), y = M2 k n i.1) ∨
      (∃ j : Fin n, y = P2 k n (j.1 + 1)) :=
  (stage2_all hR k n).L_targets_iff hy

/-- Global `ShiftWall` at `T2 k n = P2 k n n` for all `k, n : ℕ`. -/
theorem T2_shiftWall (hR : presents (· ≤ 2) false rows) (k n : ℕ) :
    ShiftWall rows (T2 k n) :=
  (stage2_all hR k n).wall

/-- **First beyond-core double `P₃` chain (at `L2 1 0 = coreBound * ω ^ (ω * 2)`):**
`L2 1 0` has two distinct strictly ordered sharp `P₃` witnesses `M2 1 0 0` and `M2 1 0 1`. -/
theorem first_beyond_core_double_P3_chain (hR : presents (· ≤ 2) false rows) :
    rows 2 (L2 1 0) (M2 1 0 0) ∧
    rows 1 (M2 1 0 0) (M2 1 0 0 + 1) ∧
    (∀ z, M2 1 0 0 + 1 < z → ¬ rows 1 (M2 1 0 0) z) ∧
    rows 2 (L2 1 0) (M2 1 0 1) ∧
    rows 1 (M2 1 0 1) (M2 1 0 1 + 1) ∧
    (∀ z, M2 1 0 1 + 1 < z → ¬ rows 1 (M2 1 0 1) z) ∧
    M2 1 0 0 + 1 < M2 1 0 1 := by
  refine ⟨L2_rowTwo_M2 hR 1 0 ⟨0, by decide⟩,
    M2_rowOne_succ hR 1 0 ⟨0, by decide⟩,
    fun z hz => M2_not_rowOne_above_succ hR 1 0 ⟨0, by decide⟩ hz,
    L2_rowTwo_M2 hR 1 0 ⟨1, by decide⟩,
    M2_rowOne_succ hR 1 0 ⟨1, by decide⟩,
    fun z hz => M2_not_rowOne_above_succ hR 1 0 ⟨1, by decide⟩ hz,
    ?_⟩
  have hsucc : Order.succ (M2 1 0 0) < M2 1 0 1 :=
    (M2_isSuccLimit 1 0 1).succ_lt (M2_strictMono 1 0 (by decide))
  simpa only [Order.succ_eq_add_one] using hsucc

/-- **Cofinal `<₂`-predecessor lower bound up to `coreBound * ω ^ (ω ^ 2)`:**
no ordinal `0 < y < coreBound * ω ^ (ω ^ 2)` has cofinal `<₂`-predecessors in `S2`. -/
theorem coreBound_mul_omega_pow_omega_sq_le_of_cofinal_rowTwo {y : Ord} (hy0 : 0 < y)
    (hcof : ∀ a < y, ∃ x, a < x ∧ x < y ∧ S2 2 x y) :
    coreBound * ω ^ (ω ^ (2 : Ord)) ≤ y := by
  by_contra hlt
  obtain ⟨k, hk⟩ := exists_T2_gt_of_lt_omega_pow_omega_sq (lt_of_not_ge hlt)
  exact (stage2_all S2_presents k 0).no_cofinal_rowTwo hy0 hk.le hcof

/-- **Pure-`R₃` `<₃`-source bound past `coreBound * ω ^ (ω ^ 2)` (Lineages II-7):**
in every pure-`R₃` presentation `R`, every proper `<₃`-source `a` satisfies
`coreBound * ω ^ (ω ^ 2) < a`. -/
theorem coreBound_mul_omega_pow_omega_sq_lt_third_source {R : Rows}
    (hR : presents (· ≤ 3) false R) {a c : Ord} (hac : a < c) (h : R 3 a c) :
    coreBound * ω ^ (ω ^ (2 : Ord)) < a := by
  have hge : Order.succ (coreBound * ω ^ (ω ^ (2 : Ord))) ≤ a := by
    apply third_source_ge_of_pureR2 hR _ hac h
    intro b hblim hb
    obtain ⟨y, hy0, hyb, hycof⟩ := hb 0 hblim.bot_lt
    have hlt : coreBound * ω ^ (ω ^ (2 : Ord)) < b :=
      (coreBound_mul_omega_pow_omega_sq_le_of_cofinal_rowTwo hy0 hycof).trans_lt hyb
    exact Order.succ_le_of_lt hlt
  exact (Order.lt_succ (coreBound * ω ^ (ω ^ (2 : Ord)))).trans_le hge

/-- No `<₃`-target lies at or below `Order.succ (coreBound * ω ^ (ω ^ 2))`. -/
theorem rowTargets3_above_coreBound_mul_omega_pow_omega_sq {R : Rows}
    (hR : presents (· ≤ 3) false R) :
    RowTargetsAbove R 3 (Order.succ (coreBound * ω ^ (ω ^ (2 : Ord)))) := fun _ _ hac h =>
  Order.succ_le_of_lt ((coreBound_mul_omega_pow_omega_sq_lt_third_source hR hac h).trans hac)

/-- **Pure-`R₃` / pure-`R₂` agreement through `Order.succ (coreBound * ω ^ (ω ^ 2))` (II-7).** -/
theorem agreement_through_coreBound_mul_omega_pow_omega_sq {R : Rows}
    (hR : presents (· ≤ 3) false R) :
    ∀ b, b ≤ Order.succ (coreBound * ω ^ (ω ^ (2 : Ord))) → ∀ k, k ≤ 2 → ∀ a, (R k a b ↔ S2 k a b) :=
  lower_two_agreement_of_rowTargets hR (rowTargets3_above_coreBound_mul_omega_pow_omega_sq hR)

private lemma M2_add_one_le_T2 (k n : ℕ) (i : Fin (k + 1)) :
    M2 k n i.1 + 1 ≤ T2 k n := by
  have hi : i.1 ≤ k := Nat.lt_succ_iff.1 i.2
  have hM : M2 k n i.1 ≤ M2 k n k := (M2_strictMono k n).monotone hi
  have hM1 : M2 k n i.1 + 1 ≤ M2 k n k + 1 := by
    have h := Order.succ_le_succ hM
    simpa only [Order.succ_eq_add_one] using h
  exact hM1.trans ((P2_strictMono k n).monotone (Nat.zero_le n))

/-- **All `k + 1` iterated `P₃` chains transfer into every pure-`R₃` presentation (II-7):**
for every `k, n : ℕ` and every `i : Fin (k + 1)`,
`R 2 (L2 k n) (M2 k n i.1) ∧ R 1 (M2 k n i.1) (M2 k n i.1 + 1)`. -/
theorem iterated_P3_in_R3 {R : Rows} (hR : presents (· ≤ 3) false R) (k n : ℕ) (i : Fin (k + 1)) :
    R 2 (L2 k n) (M2 k n i.1) ∧ R 1 (M2 k n i.1) (M2 k n i.1 + 1) := by
  have hT_le : T2 k n ≤ Order.succ (coreBound * ω ^ (ω ^ (2 : Ord))) :=
    ((T2_lt_omega_pow_omega_sq k n).trans (Order.lt_succ _)).le
  have hM1_le : M2 k n i.1 + 1 ≤ Order.succ (coreBound * ω ^ (ω ^ (2 : Ord))) :=
    (M2_add_one_le_T2 k n i).trans hT_le
  have hM_le : M2 k n i.1 ≤ Order.succ (coreBound * ω ^ (ω ^ (2 : Ord))) :=
    (lt_add_one _).le.trans hM1_le
  exact ⟨(agreement_through_coreBound_mul_omega_pow_omega_sq hR _ hM_le 2 le_rfl _).2
      (L2_rowTwo_M2 S2_presents k n i),
    (agreement_through_coreBound_mul_omega_pow_omega_sq hR _ hM1_le 1 (by decide) _).2
      (M2_rowOne_succ S2_presents k n i)⟩

/-- **All iterated `P₃` chains and post-`P₃` `<₂`-reentries transfer into every pure-`R₃` presentation.** -/
theorem iterated_P3_reentry_in_R3 {R : Rows} (hR : presents (· ≤ 3) false R) (k n : ℕ)
    (i : Fin (k + 1)) (j : Fin n) :
    R 2 (L2 k n) (M2 k n i.1) ∧ R 1 (M2 k n i.1) (M2 k n i.1 + 1) ∧
    R 2 (L2 k n) (P2 k n (j.1 + 1)) := by
  have hT_le : T2 k n ≤ Order.succ (coreBound * ω ^ (ω ^ (2 : Ord))) :=
    ((T2_lt_omega_pow_omega_sq k n).trans (Order.lt_succ _)).le
  have hP_le : P2 k n (j.1 + 1) ≤ Order.succ (coreBound * ω ^ (ω ^ (2 : Ord))) :=
    ((P2_strictMono k n).monotone (Nat.succ_le_of_lt j.2)).trans hT_le
  have hM := iterated_P3_in_R3 hR k n i
  exact ⟨hM.1, hM.2,
    (agreement_through_coreBound_mul_omega_pow_omega_sq hR _ hP_le 2 le_rfl _).2
      (L2_rowTwo_P2 S2_presents k n j)⟩

/-- **Sharp `<₁`-reach at every `M2 k n i` transfers into every pure-`R₃` presentation:**
no `z > M2 k n i + 1` satisfies `R 1 (M2 k n i) z`. -/
theorem M2_not_rowOne_above_succ_in_R3 {R : Rows} (hR : presents (· ≤ 3) false R) (k n : ℕ)
    (i : Fin (k + 1)) {z : Ord} (hz : M2 k n i.1 + 1 < z) : ¬ R 1 (M2 k n i.1) z := by
  intro h1
  have hM1_lt : M2 k n i.1 + 1 < coreBound * ω ^ (ω ^ (2 : Ord)) :=
    (M2_add_one_le_T2 k n i).trans_lt (T2_lt_omega_pow_omega_sq k n)
  have hM2_le : M2 k n i.1 + 2 ≤ Order.succ (coreBound * ω ^ (ω ^ (2 : Ord))) := by
    rw [show M2 k n i.1 + 2 = Order.succ (M2 k n i.1 + 1) by
      rw [Order.succ_eq_add_one, add_assoc]; norm_num]
    exact Order.succ_le_succ hM1_lt.le
  have h2z : M2 k n i.1 + 2 ≤ z := by
    rw [show M2 k n i.1 + 2 = Order.succ (M2 k n i.1 + 1) by
      rw [Order.succ_eq_add_one, add_assoc]; norm_num]
    exact Order.succ_le_of_lt hz
  have h1_two : R 1 (M2 k n i.1) (M2 k n i.1 + 2) :=
    rowOne_between hR (by decide) le_self_add h2z h1
  have hS2 : S2 1 (M2 k n i.1) (M2 k n i.1 + 2) :=
    (agreement_through_coreBound_mul_omega_pow_omega_sq hR _ hM2_le 1 (by decide) _).1 h1_two
  exact M2_not_rowOne_above_succ S2_presents k n i
    ((add_lt_add_iff_left (M2 k n i.1)).2 (by norm_num)) hS2

end LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq

#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.L2_rowOne_all
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.L2_rowTwo_B2
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.B2_unique_pred
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.B2_not_rowOne
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.B2_block_shift
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.L2_rowTwo_M2
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.M2_unique_pred
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.M2_rowOne_succ
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.M2_not_rowOne_above_succ
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.L2_rowTwo_P2
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.P2_unique_pred
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.P2_not_rowOne
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.P2_block_shift
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.L2_rowTwo_targets_iff
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.T2_shiftWall
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.first_beyond_core_double_P3_chain
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.coreBound_mul_omega_pow_omega_sq_le_of_cofinal_rowTwo
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.coreBound_mul_omega_pow_omega_sq_lt_third_source
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.rowTargets3_above_coreBound_mul_omega_pow_omega_sq
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.agreement_through_coreBound_mul_omega_pow_omega_sq
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.iterated_P3_in_R3
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.iterated_P3_reentry_in_R3
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq.M2_not_rowOne_above_succ_in_R3
