import LogicUnity.CrossRepo.RnBeyondCoreOmegaFork

/-!
# RnBeyondCoreShiftWall: Global `ShiftWall` at `Mw + 1 = coreBound · (ω^ω + ω) + 1`, Complete `<₂`-Target Classification of `Lw`, General `ShiftWall` First-Target Law, and Pure-`R₃` Transfer Past `coreBound · (ω^(ω + 1) + 1)` (II-7)

Continues `RnBeyondCoreOmegaFork` (A-R1095) unconditionally in pure `R₂` (`presents (· ≤ 2) false rows`)
and pure `R₃` (`presents (· ≤ 3) false R`, Lineages II-7):

1. **Refutation of A-R1095's caveat & complete global `<₂`-target classification of `Lw := coreBound * ω ^ ω`:**
   * `no_linked_P3_below_Lw`: no `u < Lw` satisfies `rows 1 u Lw` and `∃ v w, u < v ∧ v < w ∧ rows 2 u v ∧ rows 1 v w`.
   * `Lw_not_rowTwo_above_Mw`: `∀ z > Mw, ¬ rows 2 Lw z` (where `Mw := coreBound * (ω ^ ω + ω)`).
   * `Lw_targets_iff`: for every `y > Lw` in all of `Ord`,
     `rows 2 Lw y ↔ (∃ k : ℕ, y = coreBound * (ω ^ ω + (k + 1))) ∨ y = coreBound * (ω ^ ω + ω)`.

2. **Global `ShiftWall` at `W0 := Mw + 1 = coreBound * (ω ^ ω + ω) + 1`:**
   * `W0_shiftWall`: `ShiftWall rows W0`.
   * `W0_shift`, `W0_mul_nat_shiftWall`, `W0_mul_nat_shift`: global translation isomorphisms at
     `W0` and every finite multiple `W0 * k` (`k : ℕ`).
   * `shifted_omega_fork`, `shifted_limit_target`, `shifted_P3_sharp`: every `W0 * k`-block carries
     an exact shifted copy of the `ω`-branch fork, limit `<₂`-target, and sharp `P₃` configuration.

3. **General `ShiftWall` first-target law at `X * ω` (for any `ShiftWall rows X` with `coreBound * 2 ≤ X`):**
   * `ShiftWall.mul_omega_no_target_lt_coreBound`: `∀ a, 0 < a → a < coreBound → ¬ rows 2 (X * ω) (X * ω + a)`.
   * `ShiftWall.mul_omega_block_shift`: `(X * ω, X * ω + coreBound)` shifts isomorphically to `(0, coreBound)`.
   * `ShiftWall.mul_omega_rowTwo_add_coreBound`: `rows 2 (X * ω) (X * ω + coreBound)`.
   * `ShiftWall.mul_omega_add_coreBound_unique_pred`: `X * ω` is the unique proper `<₂`-predecessor of `X * ω + coreBound`.
   * `ShiftWall.mul_omega_add_coreBound_not_rowOne`: `∀ z > X * ω + coreBound, ¬ rows 1 (X * ω + coreBound) z`.

4. **Instantiation at `Lw1 := coreBound * ω ^ (ω + 1) = W0 * ω` and Pure-`R₃` transfer (II-7):**
   * `W0_mul_omega_eq`: `W0 * ω = coreBound * ω ^ (ω + 1)`.
   * `Lw1_rowOne_all`, `Lw1_rowTwo_add_coreBound`, `Lw1_add_coreBound_unique_pred`,
     `Lw1_add_coreBound_not_rowOne`, `Lw1_block_shift`.
   * `Lw1_add_coreBound_lt_of_cofinal_rowTwo`: every `y > 0` with cofinal `<₂`-predecessors in `S2`
     satisfies `coreBound * (ω ^ (ω + 1) + 1) < y`.
   * `Lw1_add_coreBound_lt_third_source`: in every `presents (· ≤ 3) false R`, every proper
     `<₃`-source satisfies `coreBound * (ω ^ (ω + 1) + 1) < a`.
   * `agreement_through_succ_Lw1_add_coreBound`: full `R₃`/`R₂` agreement at every target
     `≤ Order.succ (coreBound * (ω ^ (ω + 1) + 1))`.
   * `Lw1_first_pair_in_R3`, `Lw1_add_coreBound_not_rowOne_in_R3`, and `shifted_P3_in_R3`:
     transfer of the `ω + 1` first pair and all `k`-th shifted `ω`-forks and sharp `P₃`
     configurations into every pure-`R₃` presentation `R`.
-/

namespace LogicUnity.CrossRepo.RnBeyondCoreShiftWall

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open Alexander313.Wilken.PureRelations (R1_iff_finiteReflection R2_of_finiteExtensionReflection
  PreservesPattern)
open LogicUnity.CrossRepo.R3FirstReduct
open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents third_source_ge_of_pureR2)
open LogicUnity.CrossRepo.R3CoreAgreement (coreBound_lt_of_cofinal_rowTwo)
open LogicUnity.CrossRepo.RnSerialCalibration (rows_le rows_refl rows2_rows1 not_rows1_succ)
open LogicUnity.CrossRepo.RnAnFamily (rows1_between)
open LogicUnity.CrossRepo.RnBeyondCore (coreBound_pos coreBound_min1_of
  coreBound_rowOne_all not_rowTwo_from_coreBound)
open LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega (ShiftWall shift_of_const_on
  exists_mul_nat_lt_of_lt_mul_omega exists_block_of_lt_mul_omega mul_nat_lt_mul_omega
  L T L_zero T_zero L_succ_eq T_succ_eq coreBound_le_T T_pos L_pos
  T_mul_omega_eq_L_succ T_lt_L_succ T_strictMono L_lt_mul_omega_pow_omega
  T_lt_mul_omega_pow_omega exists_T_gt_of_lt_omega_pow_omega T_eq_L_add
  T_shiftWall T_shift L_rowOne_all L_rowTwo_targets_iff L_target_not_rowOne)
open LogicUnity.CrossRepo.RnBeyondCoreOmegaFork (Lw B Mw Lw_pos B_zero B_succ B_eq_mul
  Mw_eq_mul B_strictMono Lw_le_B B_lt_Mw Lw_lt_Mw Mw_isSuccLimit
  L_block_shift Lw_const_lt Lw_no_rowTwo_crossing Lw_rowOne_all
  Lw_rowTwo_B B_succ_unique_pred B_succ_not_rowOne B_block_shift
  Lw_rowTwo_Mw Lw_targets_le_Mw not_rowOne_of_lt_Mw Mw_unique_pred
  Mw_rowOne_succ Mw_not_rowOne_above_succ Mw_add_one_lt_of_cofinal_rowTwo)
open scoped Ordinal

variable {rows : Rows}

/-! ### 0. Basic definitions and ordinal arithmetic -/

/-- The global shift wall `W0 := Mw + 1 = coreBound * (ω ^ ω + ω) + 1`. -/
noncomputable def W0 : Ord := Mw + 1

/-- The next limit level `Lw1 := coreBound * ω ^ (ω + 1)`. -/
noncomputable def Lw1 : Ord := coreBound * ω ^ (ω + 1)

private theorem lt_add_pos (a : Ord) {b : Ord} (hb : 0 < b) : a < a + b := by
  simpa using (add_lt_add_iff_left a).2 hb

private theorem sub_lt_of_lt_add' {a b c : Ord} (hab : a ≤ b) (hbc : b < a + c) : b - a < c := by
  rwa [← add_lt_add_iff_left a, Ordinal.add_sub_cancel_of_le hab]

theorem W0_eq : W0 = coreBound * (ω ^ ω + ω) + 1 := by
  rw [W0, Mw_eq_mul]

theorem Lw_lt_W0 : Lw < W0 :=
  Lw_lt_Mw.trans (lt_add_one Mw)

theorem W0_pos : (0 : Ord) < W0 :=
  Lw_pos.trans Lw_lt_W0

theorem coreBound_mul_two_le_W0 : coreBound * 2 ≤ W0 := by
  have h2 : (2 : Ord) ≤ ω ^ ω := by
    have h1 : (2 : Ord) < ω := Ordinal.natCast_lt_omega0 2
    have h3 : ω ≤ ω ^ ω := by
      simpa using (Ordinal.opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 omega0_pos))
    exact h1.le.trans h3
  have hmul : coreBound * 2 ≤ Lw := mul_le_mul_of_nonneg_left h2 coreBound_pos.le
  exact hmul.trans Lw_lt_W0.le

theorem coreBound_le_W0 : coreBound ≤ W0 := by
  have h12 : (1 : Ord) ≤ 2 := by norm_num
  have hle : coreBound ≤ coreBound * 2 := by
    simpa using mul_le_mul_of_nonneg_left h12 coreBound_pos.le
  exact hle.trans coreBound_mul_two_le_W0

theorem W0_mul_omega_eq : W0 * ω = Lw1 := by
  apply le_antisymm
  · have hW0_le : W0 ≤ coreBound * (ω ^ ω * 2) := by
      have h1 : (1 : Ord) < coreBound := by
        simpa using RnBeyondCore.hardWall_lt_coreBound S2_presents
          (RnBeyondCore.hardWall_add_one S2_presents
            (RnSerialCalibration.hardWall_zero S2_presents))
      have hlt : W0 < coreBound * (ω ^ ω + ω + 1) := by
        rw [W0_eq, mul_add coreBound (ω ^ ω + ω) 1, mul_one]
        exact (add_lt_add_iff_left _).2 h1
      have hle : ω ^ ω + ω + 1 ≤ ω ^ ω * 2 := by
        rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one, add_assoc]
        apply add_le_add_right
        have hlt1 : ω + 1 < ω ^ ω := by
          have h2 : ω + 1 < ω ^ (2 : Ord) := by
            have hsq : ω ^ (2 : Ord) = ω * ω := by
              rw [show (2 : Ord) = (1 : Ord) + 1 by norm_num, opow_add, opow_one]
            rw [hsq]
            have h1w : (1 : Ord) < ω := by simp
            have hle1 : ω + 1 < ω + ω := (add_lt_add_iff_left ω).2 h1w
            have h2w : ω + ω ≤ ω * ω := by
              rw [show ω + ω = ω * 2 by rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]]
              exact mul_le_mul_of_nonneg_left (Ordinal.natCast_lt_omega0 2).le omega0_pos.le
            exact hle1.trans_le h2w
          exact h2.trans ((Ordinal.isNormal_opow (by norm_num : (1 : Ord) < ω)).strictMono
            (Ordinal.natCast_lt_omega0 2))
        exact hlt1.le
      exact hlt.le.trans (mul_le_mul_of_nonneg_left hle coreBound_pos.le)
    have hmul := mul_le_mul_of_nonneg_right hW0_le omega0_pos.le
    have h2w : (2 : Ord) * ω = ω :=
      Ordinal.mul_omega0 (by norm_num : (0 : Ord) < 2) (Ordinal.natCast_lt_omega0 2)
    calc W0 * ω ≤ (coreBound * (ω ^ ω * 2)) * ω := hmul
      _ = coreBound * (ω ^ ω * (2 * ω)) := by simp [mul_assoc]
      _ = coreBound * (ω ^ ω * ω) := by rw [h2w]
      _ = Lw1 := by rw [Lw1, opow_add, opow_one]
  · have hle : Lw ≤ W0 := Lw_lt_W0.le
    calc Lw1 = coreBound * (ω ^ ω * ω) := by rw [Lw1, opow_add, opow_one]
      _ = Lw * ω := by rw [Lw, mul_assoc]
      _ ≤ W0 * ω := mul_le_mul_of_nonneg_right hle omega0_pos.le

theorem Lw1_eq_mul : Lw1 = coreBound * ω ^ (ω + 1) := rfl

theorem Lw1_add_coreBound_eq : Lw1 + coreBound = coreBound * (ω ^ (ω + 1) + 1) := by
  rw [Lw1, mul_add, mul_one]

theorem Lw1_pos : (0 : Ord) < Lw1 := by
  rw [← W0_mul_omega_eq]
  exact mul_pos W0_pos omega0_pos

/-! ### 1. Complete global `<₂`-target classification of `Lw` and `ShiftWall rows W0` -/

private theorem block_no_rowOne_above_top (hR : presents (· ≤ 2) false rows) {base a z : Ord}
    (hsh : ∀ {p q : Ord}, 0 < p → p ≤ q → q < coreBound → (rows 1 (base + p) (base + q) ↔ rows 1 p q))
    (ha0 : 0 < a) (hac : a < coreBound) (hz : base + coreBound ≤ z) :
    ¬ rows 1 (base + a) z := by
  intro h1
  obtain ⟨H, hHmem, haH⟩ := RnUnmarkedCore313.unmarkedMaxima_cofinal_coreBound hac
  have hH_lt : H < coreBound := RnKappaIndex.canonical_lt_coreBound
    ⟨H, by rwa [RnKappaIndex.canonicalRange_two_eq]⟩
  have hH_wall : RnSerialCalibration.HardWall rows H :=
    ((RnKappaIndex.mem_canonicalRange_iff hR).1
      (by rwa [RnKappaIndex.canonicalRange_two_eq])).2
  have hH1_lt : H + 1 < coreBound :=
    RnBeyondCore.hardWall_lt_coreBound hR (RnBeyondCore.hardWall_add_one hR hH_wall)
  have hle1 : base + a ≤ base + (H + 1) :=
    (add_le_add_iff_left base).2 (haH.trans (lt_add_one H).le)
  have hle2 : base + (H + 1) ≤ z :=
    ((add_lt_add_iff_left base).2 hH1_lt).le.trans hz
  have h1' : rows 1 (base + a) (base + (H + 1)) := rows1_between hR hle1 hle2 h1
  have h1a : rows 1 a (H + 1) := (hsh ha0 (haH.trans (lt_add_one H).le) hH1_lt).1 h1'
  exact hH_wall a haH (H + 1) (lt_add_one H) h1a

private theorem exists_block_fin {base x : Ord} :
    ∀ k : ℕ, base < x → x ≤ base + coreBound * (k : Ord) →
      (∃ i : Fin k, x = base + coreBound * ((i.val + 1 : ℕ) : Ord)) ∨
      (∃ i : Fin k, ∃ a : Ord, 0 < a ∧ a < coreBound ∧ x = base + coreBound * (i.val : Ord) + a)
  | 0, hbx, hxle => by simp at hxle; exact absurd hbx (not_lt.2 hxle)
  | k + 1, hbx, hxle => by
    rcases le_or_gt x (base + coreBound * (k : Ord)) with hle | hgt
    · rcases exists_block_fin k hbx hle with ⟨i, hi⟩ | ⟨i, a, ha0, hac, ha⟩
      · exact Or.inl ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      · exact Or.inr ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, a, ha0, hac, ha⟩
    · have htop : base + coreBound * ((k + 1 : ℕ) : Ord) =
          base + coreBound * (k : Ord) + coreBound := by
        rw [Nat.cast_succ, mul_add_one, add_assoc]
      rcases hxle.eq_or_lt with rfl | hlt
      · exact Or.inl ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
      · let a := x - (base + coreBound * (k : Ord))
        have ha_eq : base + coreBound * (k : Ord) + a = x :=
          Ordinal.add_sub_cancel_of_le hgt.le
        have ha0 : 0 < a := by
          rw [← add_lt_add_iff_left (base + coreBound * (k : Ord)), add_zero, ha_eq]; exact hgt
        have hac : a < coreBound := by
          rw [← add_lt_add_iff_left (base + coreBound * (k : Ord)), ha_eq, ← htop]; exact hlt
        exact Or.inr ⟨⟨k, Nat.lt_succ_self k⟩, a, ha0, hac, ha_eq.symm⟩

private theorem L_no_rowOne_above_T' (hR : presents (· ≤ 2) false rows) (k : ℕ)
    {u z : Ord} (hLu : L k < u) (huT : u ≤ T k) (hTz : T k < z) :
    ¬ rows 1 u z := by
  rw [T_eq_L_add k] at huT hTz
  rcases exists_block_fin k hLu huT with ⟨i, rfl⟩ | ⟨i, a, ha0, hac, rfl⟩
  · have hi_le : L k + coreBound * ((i.val + 1 : ℕ) : Ord) ≤ L k + coreBound * (k : Ord) :=
      (add_le_add_iff_left _).2
        (mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt) coreBound_pos.le)
    have heq : L k + coreBound * ((i.val + 1 : ℕ) : Ord) =
        coreBound * (ω ^ (k : Ord) + ((i.val + 1 : ℕ) : Ord)) := by
      rw [L, mul_add]
    rw [heq] at hi_le ⊢
    exact L_target_not_rowOne hR k i (hi_le.trans_lt hTz)
  · have htop_le : L k + coreBound * (i.val : Ord) + coreBound ≤ L k + coreBound * (k : Ord) := by
      rw [add_assoc, ← mul_add_one, ← Nat.cast_succ]
      exact (add_le_add_iff_left _).2
        (mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt) coreBound_pos.le)
    exact block_no_rowOne_above_top hR (fun hp hpq hq => (L_block_shift hR k i hp hpq hq).1)
      ha0 hac (htop_le.trans hTz.le)

private theorem exists_T_bracket {u : Ord} (hcu : coreBound < u) (huL : u < Lw) :
    ∃ n : ℕ, T n < u ∧ u ≤ T (n + 1) := by
  obtain ⟨m, hm⟩ := exists_T_gt_of_lt_omega_pow_omega huL
  induction m with
  | zero => rw [T_zero] at hm; exact absurd hcu (not_lt.2 hm.le)
  | succ k ih =>
    rcases le_or_gt u (T k) with hle | hgt
    · rcases hle.eq_or_lt with rfl | hlt
      · cases k with
        | zero => rw [T_zero] at hcu; exact absurd hcu (lt_irrefl _)
        | succ j => exact ⟨j, T_strictMono (Nat.lt_succ_self j), le_rfl⟩
      · exact ih hlt
    · exact ⟨k, hgt, hm.le⟩

private theorem T_mul_nat_add_Lw (n k : ℕ) : T n * (k : Ord) + Lw = Lw := by
  have hT_eq : T n = coreBound * (ω ^ (n : Ord) + (n : Ord)) := by
    rw [T_eq_L_add n, L, mul_add]
  have hlt : (ω ^ (n : Ord) + (n : Ord)) * (k : Ord) < ω ^ ω := by
    have h1 : ω ^ (n : Ord) + (n : Ord) < ω ^ ((n + 1 : ℕ) : Ord) := by
      have hn1 : (n : Ord) < ω ^ (n : Ord) * ω := by
        have hnw : (n : Ord) < ω := Ordinal.natCast_lt_omega0 n
        have h1w : (1 : Ord) ≤ ω ^ (n : Ord) := Order.one_le_iff_pos.2 (opow_pos _ omega0_pos)
        calc (n : Ord) < ω := hnw
          _ = 1 * ω := (one_mul ω).symm
          _ ≤ ω ^ (n : Ord) * ω := mul_le_mul_of_nonneg_right h1w omega0_pos.le
      rw [Nat.cast_succ, opow_add, opow_one]
      have h2 : ω ^ (n : Ord) + (n : Ord) < ω ^ (n : Ord) + ω ^ (n : Ord) := by
        apply (add_lt_add_iff_left _).2
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · exact (Ordinal.natCast_lt_omega0 n).trans_le
            (by simpa using Ordinal.opow_le_opow_right omega0_pos (show (1 : Ord) ≤ (n : Ord) by exact_mod_cast Nat.pos_of_ne_zero hn0))
      have h3 : ω ^ (n : Ord) + ω ^ (n : Ord) ≤ ω ^ (n : Ord) * ω := by
        rw [show ω ^ (n : Ord) + ω ^ (n : Ord) = ω ^ (n : Ord) * 2 by
          rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]]
        exact mul_le_mul_of_nonneg_left (Ordinal.natCast_lt_omega0 2).le (opow_pos _ omega0_pos).le
      exact h2.trans_le h3
    have h2 : (ω ^ (n : Ord) + (n : Ord)) * (k : Ord) < ω ^ ((n + 1 : ℕ) : Ord) * ω := by
      have hk : (k : Ord) < ω := Ordinal.natCast_lt_omega0 k
      calc (ω ^ (n : Ord) + (n : Ord)) * (k : Ord)
          ≤ ω ^ ((n + 1 : ℕ) : Ord) * (k : Ord) := mul_le_mul_of_nonneg_right h1.le zero_le
        _ < ω ^ ((n + 1 : ℕ) : Ord) * ω :=
            mul_lt_mul_of_pos_left hk (opow_pos _ omega0_pos)
    have h3 : ω ^ ((n + 1 : ℕ) : Ord) * ω = ω ^ ((n + 2 : ℕ) : Ord) := by
      rw [Nat.cast_succ (n + 1), opow_add, opow_one]
    rw [h3] at h2
    exact h2.trans ((Ordinal.isNormal_opow (by norm_num : (1 : Ord) < ω)).strictMono
      (Ordinal.natCast_lt_omega0 (n + 2)))
  have hadd : (ω ^ (n : Ord) + (n : Ord)) * (k : Ord) + ω ^ ω = ω ^ ω := by
    apply le_antisymm _ le_add_self
    refine le_of_forall_lt fun c hc => ?_
    rcases lt_or_ge c ((ω ^ (n : Ord) + (n : Ord)) * (k : Ord)) with hca | hac
    · exact hca.trans hlt
    · have hsub : c - (ω ^ (n : Ord) + (n : Ord)) * (k : Ord) < ω ^ ω :=
        sub_lt_of_lt_add' hac hc
      rw [← Ordinal.add_sub_cancel_of_le hac]
      exact Ordinal.isPrincipal_add_omega0_opow ω hlt hsub
  rw [hT_eq, mul_assoc, Lw, ← mul_add, hadd]

/-- **No linked `P₃` below `Lw`:** no `u < Lw` simultaneously reaches `Lw` in row 1 and
anchors a `P₃` configuration `u <₂ v <₁ w`. -/
theorem no_linked_P3_below_Lw (hR : presents (· ≤ 2) false rows) :
    ∀ u < Lw, rows 1 u Lw → ∀ v w, u < v → v < w → rows 2 u v → rows 1 v w → False := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro huL hu1 v w huv hvw h2uv h1vw
    rcases lt_trichotomy u coreBound with huc | rfl | hcu
    · have hcL : coreBound ≤ Lw := by
        rw [← T_zero]; exact (T_lt_mul_omega_pow_omega 0).le
      exact coreBound_min1_of hR u huc (rows1_between hR huc.le hcL hu1)
    · exact not_rowTwo_from_coreBound hR huv h2uv
    · obtain ⟨n, hTn_u, hu_Tn1⟩ := exists_T_bracket hcu huL
      rcases lt_trichotomy u (L (n + 1)) with huL1 | rfl | hL1u
      · have hu_mul : u < T n * ω := by rwa [T_mul_omega_eq_L_succ n]
        obtain ⟨k, hku, huk⟩ := exists_block_of_lt_mul_omega hu_mul
        rcases hku.eq_or_lt with rfl | hku_lt
        · exact ((T_shiftWall hR n).mul_nat hR k _ le_rfl).2 v huv h2uv
        · have hk_pos : 1 ≤ k := by
            by_contra hk0
            have hk' : k = 0 := by omega
            subst hk'
            simp only [zero_add, Nat.cast_one, mul_one] at huk
            exact hTn_u.not_ge huk.le
          let base := T n * (k : Ord)
          let u' := u - base
          let v' := v - base
          let w' := w - base
          have hu_eq : base + u' = u := Ordinal.add_sub_cancel_of_le hku_lt.le
          have hv_eq : base + v' = v := Ordinal.add_sub_cancel_of_le (hku_lt.le.trans huv.le)
          have hw_eq : base + w' = w := Ordinal.add_sub_cancel_of_le (hku_lt.le.trans (huv.trans hvw).le)
          have hu'_pos : 0 < u' := by
            rw [← add_lt_add_iff_left base, add_zero, hu_eq]; exact hku_lt
          have hu'_lt_T : u' < T n := by
            rw [← add_lt_add_iff_left base, hu_eq, ← mul_add_one, ← Nat.cast_succ]; exact huk
          have hu'_lt_u : u' < u := hu'_lt_T.trans hTn_u
          have hu'_lt_Lw : u' < Lw := hu'_lt_u.trans huL
          have hu'v' : u' < v' := by
            rw [← add_lt_add_iff_left base, hu_eq, hv_eq]; exact huv
          have hv'w' : v' < w' := by
            rw [← add_lt_add_iff_left base, hv_eq, hw_eq]; exact hvw
          have h2u'v' : rows 2 u' v' := by
            have hsh := (T_shiftWall hR n).mul_nat_shift hR k hu'_pos hu'v'.le
            rw [hu_eq, hv_eq] at hsh
            exact hsh.2.1 h2uv
          have h1v'w' : rows 1 v' w' := by
            have hsh := (T_shiftWall hR n).mul_nat_shift hR k (hu'_pos.trans hu'v') hv'w'.le
            rw [hv_eq, hw_eq] at hsh
            exact hsh.1.1 h1vw
          have h1u'L : rows 1 u' Lw := by
            have hsh := (T_shiftWall hR n).mul_nat_shift hR k hu'_pos hu'_lt_Lw.le
            rw [hu_eq, T_mul_nat_add_Lw n k] at hsh
            exact hsh.1.1 hu1
          exact ih u' hu'_lt_u hu'_lt_Lw h1u'L v' w' hu'v' hv'w' h2u'v' h1v'w'
      · obtain ⟨i, hi⟩ := (L_rowTwo_targets_iff hR (n + 1) huv).1 h2uv
        rw [hi] at hvw h1vw
        exact L_target_not_rowOne hR (n + 1) i hvw h1vw
      · exact L_no_rowOne_above_T' hR (n + 1) hL1u hu_Tn1 (T_lt_mul_omega_pow_omega (n + 1)) hu1

/-- **Refutation of A-R1095's scope caveat:** `Lw = coreBound * ω ^ ω` has **no** `<₂`-target
strictly above `Mw = coreBound * (ω ^ ω + ω)` in all of `Ord`. -/
theorem Lw_not_rowTwo_above_Mw (hR : presents (· ≤ 2) false rows) {z : Ord} (hz : Mw < z) :
    ¬ rows 2 Lw z := by
  intro h2z
  have hMw1_lt : Mw + 1 < z := by
    have hlim := RnAllRowCore313.strict_row_target_isLimit hR
      (by decide : 2 ≤ 2) le_rfl (by decide : 2 ≤ 2) (Lw_lt_Mw.trans hz) h2z
    have hne : z ≠ Mw + 1 := by
      intro heq
      rw [heq, ← Order.succ_eq_add_one] at hlim
      exact Order.not_isSuccLimit_succ Mw hlim
    exact (Order.add_one_le_of_lt hz).lt_of_ne' hne
  have h2w : Alexander313.Wilken.PureRelations.R2 Lw z := by
    rwa [(RnWilken313.agree hR).2] at h2z
  let F : Finset Ord := {Lw, Mw, Mw + 1}
  have hF_lt : ∀ x ∈ F, x < z := by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Lw_lt_Mw.trans hz
    · exact hz
    · exact hMw1_lt
  obtain ⟨f, hf_cov, hf_link⟩ := RnSignedCovering313.linked h2w F hF_lt
  have hLw_in : Lw ∈ F := by simp [F]
  have hMw_in : Mw ∈ F := by simp [F]
  have hMw1_in : Mw + 1 ∈ F := by simp [F]
  let u := f Lw
  let v := f Mw
  let w := f (Mw + 1)
  have hu_lt : u < Lw := hf_cov.1 _ hLw_in
  have hu1 : rows 1 u Lw := by
    rw [(RnWilken313.agree hR).1]
    exact hf_link _ hLw_in le_rfl (by rw [← (RnWilken313.agree hR).1]; exact rows2_rows1 hR h2z)
  have huv : u < v := hf_cov.2.2.1 _ hLw_in _ hMw_in Lw_lt_Mw
  have hvw : v < w := hf_cov.2.2.1 _ hMw_in _ hMw1_in (lt_add_one Mw)
  have h2uv : rows 2 u v := by
    rw [(RnWilken313.agree hR).2]
    exact hf_cov.2.2.2.2 _ hLw_in _ hMw_in
      (by rw [← (RnWilken313.agree hR).2]; exact Lw_rowTwo_Mw hR)
  have h1vw : rows 1 v w := by
    rw [(RnWilken313.agree hR).1]
    exact hf_cov.2.2.2.1 _ hMw_in _ hMw1_in
      (by rw [← (RnWilken313.agree hR).1]; exact Mw_rowOne_succ hR)
  exact no_linked_P3_below_Lw hR u hu_lt hu1 v w huv hvw h2uv h1vw

/-- **Complete global `<₂`-target classification of `Lw = coreBound * ω ^ ω` in all of `Ord`.** -/
theorem Lw_targets_iff (hR : presents (· ≤ 2) false rows) {y : Ord} (hy : Lw < y) :
    rows 2 Lw y ↔
      (∃ k : ℕ, y = coreBound * (ω ^ ω + ((k + 1 : ℕ) : Ord))) ∨
      y = coreBound * (ω ^ ω + ω) := by
  rcases le_or_gt y Mw with hyM | hMy
  · rw [Lw_targets_le_Mw hR hy hyM]
    simp only [B_eq_mul, Mw_eq_mul]
  · refine iff_of_false (Lw_not_rowTwo_above_Mw hR hMy) ?_
    rintro (⟨k, rfl⟩ | rfl)
    · have hle : coreBound * (ω ^ ω + ((k + 1 : ℕ) : Ord)) < Mw := by
        rw [← B_eq_mul]; exact B_lt_Mw (k + 1)
      exact hMy.not_gt hle
    · rw [← Mw_eq_mul] at hMy
      exact lt_irrefl _ hMy

/-- **Global `ShiftWall` at `W0 = Mw + 1 = coreBound * (ω ^ ω + ω) + 1`:**
for every `u ≤ W0`, `rows 1 u ·` is constant on `(W0, ∞)` and no `<₂`-edge crosses `W0`. -/
theorem W0_shiftWall (hR : presents (· ≤ 2) false rows) : ShiftWall rows W0 := by
  intro u hu
  rcases lt_trichotomy u Lw with huL | rfl | hLu
  · refine ⟨fun p q hp hq =>
      Lw_const_lt hR huL (Lw_lt_W0.le.trans hp.le) (Lw_lt_W0.le.trans hq.le),
      fun z hz => Lw_no_rowTwo_crossing hR huL (Lw_lt_W0.le.trans hz.le)⟩
  · refine ⟨fun p q hp hq =>
      iff_of_true (Lw_rowOne_all hR (Lw_lt_W0.le.trans hp.le))
        (Lw_rowOne_all hR (Lw_lt_W0.le.trans hq.le)),
      fun z hz => Lw_not_rowTwo_above_Mw hR ((lt_add_one Mw).trans hz)⟩
  · have hno : ∀ z, W0 < z → ¬ rows 1 u z := by
      intro z hz
      rcases hu.eq_or_lt with rfl | hu_lt
      · exact not_rows1_succ hR hz
      · have huM : u ≤ Mw := Order.lt_add_one_iff.1 hu_lt
        rcases huM.eq_or_lt with rfl | huM_lt
        · exact Mw_not_rowOne_above_succ hR hz
        · exact not_rowOne_of_lt_Mw hR hLu huM_lt ((lt_add_one Mw).le.trans hz.le)
    exact ⟨fun p q hp hq => iff_of_false (hno p hp) (hno q hq),
      fun z hz h2 => hno z hz (rows2_rows1 hR h2)⟩

/-- Global translation isomorphism at `W0 = coreBound * (ω ^ ω + ω) + 1`. -/
theorem W0_shift (hR : presents (· ≤ 2) false rows) {a b : Ord} (ha : 0 < a) (hab : a ≤ b) :
    (rows 1 (W0 + a) (W0 + b) ↔ rows 1 a b) ∧ (rows 2 (W0 + a) (W0 + b) ↔ rows 2 a b) :=
  (W0_shiftWall hR).shift hR ha hab

/-- Global `ShiftWall` at every finite multiple `W0 * k` (`k : ℕ`). -/
theorem W0_mul_nat_shiftWall (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    ShiftWall rows (W0 * (k : Ord)) :=
  (W0_shiftWall hR).mul_nat hR k

/-- Global translation isomorphism at every finite multiple `W0 * k` (`k : ℕ`). -/
theorem W0_mul_nat_shift (hR : presents (· ≤ 2) false rows) (k : ℕ) {a b : Ord}
    (ha : 0 < a) (hab : a ≤ b) :
    (rows 1 (W0 * (k : Ord) + a) (W0 * (k : Ord) + b) ↔ rows 1 a b) ∧
    (rows 2 (W0 * (k : Ord) + a) (W0 * (k : Ord) + b) ↔ rows 2 a b) :=
  (W0_shiftWall hR).mul_nat_shift hR k ha hab

/-- Every `W0 * k`-block carries an exact shifted `ω`-branch `<₂`-fork. -/
theorem shifted_omega_fork (hR : presents (· ≤ 2) false rows) (k j : ℕ) :
    rows 2 (W0 * (k : Ord) + Lw) (W0 * (k : Ord) + B (j + 1)) :=
  (W0_mul_nat_shift hR k Lw_pos (Lw_le_B (j + 1))).2.2 (Lw_rowTwo_B hR j)

/-- Every `W0 * k`-block carries an exact shifted limit `<₂`-target and sharp `P₃`. -/
theorem shifted_P3_sharp (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    rows 2 (W0 * (k : Ord) + Lw) (W0 * (k : Ord) + Mw) ∧
    rows 1 (W0 * (k : Ord) + Mw) (W0 * (k : Ord) + W0) ∧
    (∀ z > W0 * (k : Ord) + W0, ¬ rows 1 (W0 * (k : Ord) + Mw) z) := by
  refine ⟨(W0_mul_nat_shift hR k Lw_pos Lw_lt_Mw.le).2.2 (Lw_rowTwo_Mw hR),
    (W0_mul_nat_shift hR k (Lw_pos.trans Lw_lt_Mw) (lt_add_one Mw).le).1.2 (Mw_rowOne_succ hR),
    fun z hz h1 => ?_⟩
  have hbase_le : W0 * (k : Ord) + W0 ≤ z := hz.le
  let d := z - W0 * (k : Ord)
  have hd_eq : W0 * (k : Ord) + d = z :=
    Ordinal.add_sub_cancel_of_le (le_self_add.trans hbase_le)
  have hd_gt : W0 < d := by
    rw [← add_lt_add_iff_left (W0 * (k : Ord)), hd_eq]; exact hz
  rw [← hd_eq] at h1
  exact Mw_not_rowOne_above_succ hR hd_gt
    ((W0_mul_nat_shift hR k (Lw_pos.trans Lw_lt_Mw) ((lt_add_one Mw).trans hd_gt).le).1.1 h1)

/-! ### 2. General `ShiftWall` first-target law at `X * ω` -/

private theorem coreBound_le_of_mul_two_le {X : Ord} (hX2 : coreBound * 2 ≤ X) :
    coreBound ≤ X :=
  (by simpa using mul_le_mul_of_nonneg_left (by norm_num : (1 : Ord) ≤ 2) coreBound_pos.le :
    coreBound ≤ coreBound * 2).trans hX2

/-- **No short `<₂`-target above `X * ω`:** for any `ShiftWall rows X` with `coreBound ≤ X`,
no `d ∈ (X * ω, X * ω + coreBound)` satisfies `rows 2 (X * ω) d`. -/
theorem ShiftWall.mul_omega_no_target_lt_coreBound (hR : presents (· ≤ 2) false rows) {X : Ord}
    (hX : ShiftWall rows X) (hXc : coreBound ≤ X) :
    ∀ {d : Ord}, X * ω < d → d < X * ω + coreBound → ¬ rows 2 (X * ω) d := by
  have hX0 : 0 < X := coreBound_pos.trans_le hXc
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro hbd hdt
    apply hX.noShort_above hR hXc hbd hdt
    intro u hu p q hp hpd hq hqd
    rcases hu.lt_or_eq with hu_lt | rfl
    · exact ⟨hX.mul_omega_const_lt hR hX0 hu_lt hp.le hq.le,
        iff_of_false (hX.mul_omega_no_rowTwo_crossing hR hX0 hu_lt hp.le)
          (hX.mul_omega_no_rowTwo_crossing hR hX0 hu_lt hq.le)⟩
    · exact ⟨iff_of_true (hX.mul_omega_rowOne_all hR hXc hp.le)
          (hX.mul_omega_rowOne_all hR hXc hq.le),
        iff_of_false (ih p hpd hp (hpd.trans hdt)) (ih q hqd hq (hqd.trans hdt))⟩

/-- **First block shift above `X * ω`:** `(X * ω, X * ω + coreBound)` shifts isomorphically
to `(0, coreBound)`. -/
theorem ShiftWall.mul_omega_block_shift (hR : presents (· ≤ 2) false rows) {X : Ord}
    (hX : ShiftWall rows X) (hXc : coreBound ≤ X) {a b : Ord}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < coreBound) :
    (rows 1 (X * ω + a) (X * ω + b) ↔ rows 1 a b) ∧
    (rows 2 (X * ω + a) (X * ω + b) ↔ rows 2 a b) := by
  have hX0 : 0 < X := coreBound_pos.trans_le hXc
  apply shift_of_const_on hR ha hab
  intro u hu p q hp hpb hq hqb
  have hpc : p < X * ω + coreBound := hpb.trans_lt ((add_lt_add_iff_left _).2 hb)
  have hqc : q < X * ω + coreBound := hqb.trans_lt ((add_lt_add_iff_left _).2 hb)
  rcases hu.lt_or_eq with hu_lt | rfl
  · exact ⟨hX.mul_omega_const_lt hR hX0 hu_lt hp.le hq.le,
      iff_of_false (hX.mul_omega_no_rowTwo_crossing hR hX0 hu_lt hp.le)
        (hX.mul_omega_no_rowTwo_crossing hR hX0 hu_lt hq.le)⟩
  · exact ⟨iff_of_true (hX.mul_omega_rowOne_all hR hXc hp.le)
        (hX.mul_omega_rowOne_all hR hXc hq.le),
      iff_of_false (ShiftWall.mul_omega_no_target_lt_coreBound hR hX hXc hp hpc)
        (ShiftWall.mul_omega_no_target_lt_coreBound hR hX hXc hq hqc)⟩

/-- Helper to build `PreservesPattern` from strict order and `rows 1`/`rows 2` on `x < y`. -/
private theorem mk_preservesPattern (hR : presents (· ≤ 2) false rows) {F : Finset Ord} {f : Ord → Ord}
    (hlt_pres : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hrel : ∀ x ∈ F, ∀ y ∈ F, x < y →
      (rows 1 (f x) (f y) ↔ rows 1 x y) ∧ (rows 2 (f x) (f y) ↔ rows 2 x y)) :
    PreservesPattern F f := by
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · constructor
    · intro heq
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact absurd heq (hlt_pres x hx y hy hlt).ne
      · rfl
      · exact absurd heq.symm (hlt_pres y hy x hx hgt).ne
    · exact congrArg f
  · constructor
    · intro hlt
      rcases lt_trichotomy x y with h | rfl | h
      · exact h
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (hlt.trans (hlt_pres y hy x hx h)) (lt_irrefl _)
    · exact hlt_pres x hx y hy
  · rw [← (RnWilken313.agree hR).1]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (hrel x hx y hy hxy).1
    · exact iff_of_true (rows_refl hR (by decide) (by decide) _)
        (rows_refl hR (by decide) (by decide) _)
    · exact iff_of_false (fun h => (hlt_pres y hy x hx hyx).not_ge (rows_le hR (by decide) h))
        (fun h => hyx.not_ge (rows_le hR (by decide) h))
  · rw [← (RnWilken313.agree hR).2]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (hrel x hx y hy hxy).2
    · exact iff_of_true (rows_refl hR (by decide) (by decide) _)
        (rows_refl hR (by decide) (by decide) _)
    · exact iff_of_false (fun h => (hlt_pres y hy x hx hyx).not_ge (rows_le hR (by decide) h))
        (fun h => hyx.not_ge (rows_le hR (by decide) h))

/-- **General first `<₂`-target at `X * ω`:** for any `ShiftWall rows X` with
`coreBound * 2 ≤ X`, `rows 2 (X * ω) (X * ω + coreBound)` holds unconditionally. -/
theorem ShiftWall.mul_omega_rowTwo_add_coreBound (hR : presents (· ≤ 2) false rows) {X : Ord}
    (hX : ShiftWall rows X) (hX2 : coreBound * 2 ≤ X) :
    rows 2 (X * ω) (X * ω + coreBound) := by
  have hXc : coreBound ≤ X := coreBound_le_of_mul_two_le hX2
  have hX0 : 0 < X := coreBound_pos.trans_le hXc
  rw [(RnWilken313.agree hR).2]
  apply R2_of_finiteExtensionReflection _ _ le_self_add
  intro F hF
  let Fl := F.filter (· < X * ω)
  have hex_k : ∃ k : ℕ, ∀ x ∈ Fl, x < X * (k : Ord) := by
    by_cases hne : Fl.Nonempty
    · obtain ⟨k, hk⟩ := exists_mul_nat_lt_of_lt_mul_omega
        (Finset.mem_filter.1 (Fl.max'_mem hne)).2
      exact ⟨k, fun x hx => (Finset.le_max' Fl x hx).trans_lt hk⟩
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hne⟩
  obtain ⟨k, hk⟩ := hex_k
  let W : Ord := X * (k : Ord)
  let base : Ord := W + coreBound
  let f : Ord → Ord := fun x => if x < X * ω then x else base + (x - X * ω)
  have hW : ShiftWall rows W := hX.mul_nat hR k
  have hW_lt : W < X * ω := mul_nat_lt_mul_omega hX0 k
  have hcore_wall : ShiftWall rows coreBound := RnBeyondCoreOmegaPowOmega.shiftWall_coreBound hR
  have hbase_wall : ShiftWall rows base := hW.add hR hcore_wall
  have hbase_lt : base < X * ω := by
    have h1 : base ≤ X * ((k + 1 : ℕ) : Ord) := by
      rw [Nat.cast_succ, mul_add_one]
      exact (add_le_add_iff_left W).2 hXc
    exact h1.trans_lt (mul_nat_lt_mul_omega hX0 (k + 1))
  have hmaps : ∀ x ∈ F, f x < X * ω := by
    intro x hx
    dsimp only [f]
    split_ifs with hlt
    · exact hlt
    · have hge : X * ω ≤ x := not_lt.1 hlt
      have hsub : x - X * ω < coreBound := sub_lt_of_lt_add' hge (hF x hx)
      have h1 : base + (x - X * ω) < W + coreBound * 2 := by
        rw [show base + (x - X * ω) = W + (coreBound + (x - X * ω)) by simp [base, add_assoc],
          show coreBound * 2 = coreBound + coreBound by
            rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]]
        exact (add_lt_add_iff_left W).2 ((add_lt_add_iff_left coreBound).2 hsub)
      have h2 : W + coreBound * 2 ≤ X * ((k + 1 : ℕ) : Ord) := by
        rw [Nat.cast_succ, mul_add_one]
        exact (add_le_add_iff_left W).2 hX2
      exact (h1.trans_le h2).trans (mul_nat_lt_mul_omega hX0 (k + 1))
  have hfix : ∀ x ∈ F, x < X * ω → f x = x := fun x _ hlt => if_pos hlt
  have hf_gt_W : ∀ x ∈ F, ¬ x < X * ω → W < f x := fun x _ hlt => by
    simp only [f, if_neg hlt, base, add_assoc]
    exact lt_add_pos W (coreBound_pos.trans_le le_self_add)
  have hlt_pres : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y := by
    intro x hx y hy hxy
    by_cases hxlt : x < X * ω <;> by_cases hylt : y < X * ω
    · simp only [f, if_pos hxlt, if_pos hylt]; exact hxy
    · rw [hfix x hx hxlt]
      exact (hk x (Finset.mem_filter.2 ⟨hx, hxlt⟩)).trans (hf_gt_W y hy hylt)
    · exact absurd (hxy.trans hylt) hxlt
    · simp only [f, if_neg hxlt, if_neg hylt]
      apply (add_lt_add_iff_left base).2
      rw [← add_lt_add_iff_left (X * ω), Ordinal.add_sub_cancel_of_le (not_lt.1 hxlt),
        Ordinal.add_sub_cancel_of_le (not_lt.1 hylt)]
      exact hxy
  have hrel : ∀ x ∈ F, ∀ y ∈ F, x < y →
      (rows 1 (f x) (f y) ↔ rows 1 x y) ∧ (rows 2 (f x) (f y) ↔ rows 2 x y) := by
    intro x hx y hy hxy
    by_cases hxlt : x < X * ω <;> by_cases hylt : y < X * ω
    · simp [f, hxlt, hylt]
    · rw [hfix x hx hxlt]
      have hxW : x ≤ W := (hk x (Finset.mem_filter.2 ⟨hx, hxlt⟩)).le
      have hyW : W < y := hW_lt.trans_le (not_lt.1 hylt)
      have hfyW : W < f y := hf_gt_W y hy hylt
      exact ⟨(hW x hxW).1 (f y) y hfyW hyW,
        iff_of_false ((hW x hxW).2 (f y) hfyW) ((hW x hxW).2 y hyW)⟩
    · exact absurd (hxy.trans hylt) hxlt
    · have hxge : X * ω ≤ x := not_lt.1 hxlt
      have hyge : X * ω ≤ y := not_lt.1 hylt
      let a := x - X * ω
      let b := y - X * ω
      have hxa : X * ω + a = x := Ordinal.add_sub_cancel_of_le hxge
      have hyb : X * ω + b = y := Ordinal.add_sub_cancel_of_le hyge
      have hab : a < b := by rw [← add_lt_add_iff_left (X * ω), hxa, hyb]; exact hxy
      have hbc : b < coreBound := by rw [← add_lt_add_iff_left (X * ω), hyb]; exact hF y hy
      have hfx : f x = W + (coreBound + a) := by simp [f, if_neg hxlt, base, add_assoc, a]
      have hfy : f y = W + (coreBound + b) := by simp [f, if_neg hylt, base, add_assoc, b]
      rw [hfx, hfy]
      rcases eq_zero_or_pos a with ha0 | ha_pos
      · have hx_eq : x = X * ω := by rw [← hxa, ha0, add_zero]
        have hb_pos : 0 < b := ha0 ▸ hab
        have hshW0 := hX.mul_nat_shift hR k coreBound_pos (le_self_add : coreBound ≤ coreBound + b)
        rw [ha0, add_zero, hx_eq, ← hyb]
        have h1_lhs : rows 1 (W + coreBound) (W + (coreBound + b)) :=
          hshW0.1.2 (coreBound_rowOne_all hR le_self_add)
        have h1_rhs : rows 1 (X * ω) (X * ω + b) :=
          hX.mul_omega_rowOne_all hR hXc le_self_add
        have h2_lhs : ¬ rows 2 (W + coreBound) (W + (coreBound + b)) := fun h2 =>
          not_rowTwo_from_coreBound hR (lt_add_pos coreBound hb_pos) (hshW0.2.1 h2)
        have h2_rhs : ¬ rows 2 (X * ω) (X * ω + b) :=
          ShiftWall.mul_omega_no_target_lt_coreBound hR hX hXc (lt_add_pos _ hb_pos)
            ((add_lt_add_iff_left _).2 hbc)
        exact ⟨iff_of_true h1_lhs h1_rhs, iff_of_false h2_lhs h2_rhs⟩
      · rw [← hxa, ← hyb]
        have hshW := hX.mul_nat_shift hR k (coreBound_pos.trans_le le_self_add)
          ((add_le_add_iff_left coreBound).2 hab.le)
        have hshC := hcore_wall.shift hR ha_pos hab.le
        have hshB := ShiftWall.mul_omega_block_shift hR hX hXc ha_pos hab.le hbc
        exact ⟨(hshW.1.trans hshC.1).trans hshB.1.symm,
          (hshW.2.trans hshC.2).trans hshB.2.symm⟩
  refine ⟨f, hmaps, hfix, mk_preservesPattern hR hlt_pres hrel, ?_⟩
  -- Unfold any `G ⊆ (< X * ω)` containing `f(F)` back into `(< X * ω + coreBound)`
  intro G hG hinc
  let D : Finset Ord := insert 0 ((G.filter (base ≤ ·)).image (fun x => x - base))
  have hD0 : (0 : Ord) ∈ D := Finset.mem_insert_self _ _
  have hDm : ∀ x ∈ G, base ≤ x → x - base ∈ D := fun x hx hbx =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, hbx⟩))
  have hD_lt : ∀ d ∈ D, d < X * ω := by
    intro d hd
    rcases Finset.mem_insert.1 hd with rfl | hd'
    · exact mul_pos hX0 omega0_pos
    · rcases Finset.mem_image.1 hd' with ⟨x, hx, rfl⟩
      exact (Ordinal.sub_le.2 le_add_self).trans_lt (hG x (Finset.mem_filter.1 hx).1)
  have hcXw : coreBound ≤ X * ω :=
    hXc.trans (by simpa using mul_le_mul_of_nonneg_left (Order.one_le_iff_pos.2 omega0_pos) hX0.le)
  have hr1 : rows 1 coreBound (X * ω) := coreBound_rowOne_all hR hcXw
  rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection] at hr1
  obtain ⟨p, hp_lt, hp_fix, hp_pres⟩ := hr1.2 D hD_lt
  have hp0 : p 0 = 0 := hp_fix 0 hD0 coreBound_pos
  let g : Ord → Ord := fun x => if x < base then x else X * ω + p (x - base)
  have hg_lt : ∀ x ∈ G, g x < X * ω + coreBound := fun x hx => by
    dsimp only [g]
    split_ifs with hlt
    · exact (hlt.trans hbase_lt).trans (lt_add_pos _ coreBound_pos)
    · exact (add_lt_add_iff_left (X * ω)).2 (hp_lt _ (hDm x hx (not_lt.1 hlt)))
  have hg_inv : ∀ x ∈ F, g (f x) = x := fun x hx => by
    by_cases hxlt : x < X * ω
    · have hxw : x < W := hk x (Finset.mem_filter.2 ⟨hx, hxlt⟩)
      have hxb : x < base := hxw.trans (lt_add_pos W coreBound_pos)
      simp only [f, if_pos hxlt, g, if_pos hxb]
    · have hge : X * ω ≤ x := not_lt.1 hxlt
      have hfx : f x = base + (x - X * ω) := by simp only [f, if_neg hxlt]
      have hfx_ge : base ≤ f x := by rw [hfx]; exact le_self_add
      have hsub : f x - base = x - X * ω := by rw [hfx, Ordinal.add_sub_cancel]
      have hsub_lt : f x - base < coreBound := by
        rw [hsub]; exact sub_lt_of_lt_add' hge (hF x hx)
      simp only [g, if_neg (not_lt.2 hfx_ge)]
      rw [hp_fix _ (hDm _ (hinc x hx) hfx_ge) hsub_lt, hsub, Ordinal.add_sub_cancel_of_le hge]
  have hg_lt_pres : ∀ x ∈ G, ∀ y ∈ G, x < y → g x < g y := by
    intro x hx y hy hxy
    by_cases hxb : x < base <;> by_cases hyb : y < base
    · simp only [g, if_pos hxb, if_pos hyb]; exact hxy
    · simp only [g, if_pos hxb, if_neg hyb]
      exact (hxb.trans hbase_lt).trans_le le_self_add
    · exact absurd (hxy.trans hyb) hxb
    · simp only [g, if_neg hxb, if_neg hyb]
      apply (add_lt_add_iff_left (X * ω)).2
      have hsub_lt : x - base < y - base := by
        rw [← add_lt_add_iff_left base, Ordinal.add_sub_cancel_of_le (not_lt.1 hxb),
          Ordinal.add_sub_cancel_of_le (not_lt.1 hyb)]
        exact hxy
      exact (hp_pres.2.1 _ (hDm x hx (not_lt.1 hxb)) _ (hDm y hy (not_lt.1 hyb))).2 hsub_lt
  have hg_rel : ∀ x ∈ G, ∀ y ∈ G, x < y →
      (rows 1 (g x) (g y) ↔ rows 1 x y) ∧ (rows 2 (g x) (g y) ↔ rows 2 x y) := by
    intro x hx y hy hxy
    by_cases hxb : x < base <;> by_cases hyb : y < base
    · simp [g, hxb, hyb]
    · simp only [g, if_pos hxb, if_neg hyb]
      have hgy_gt : base < X * ω + p (y - base) := hbase_lt.trans_le le_self_add
      have hy_ge : base ≤ y := not_lt.1 hyb
      rcases le_or_gt x W with hxW | hWx
      · have hW_y : W < y := (lt_add_pos W coreBound_pos).trans_le hy_ge
        have hW_gy : W < X * ω + p (y - base) := (lt_add_pos W coreBound_pos).trans hgy_gt
        exact ⟨(hW x hxW).1 _ y hW_gy hW_y,
          iff_of_false ((hW x hxW).2 _ hW_gy) ((hW x hxW).2 y hW_y)⟩
      · -- `W < x < W + coreBound`: `x` cannot reach `base` in row 1
        have hno_base : ∀ z, base ≤ z → ¬ rows 1 x z := by
          intro z hz h1
          have h1b : rows 1 x base := rows1_between hR hxb.le hz h1
          let a := x - W
          have hWa : W + a = x := Ordinal.add_sub_cancel_of_le hWx.le
          have ha0 : 0 < a := by rw [← add_lt_add_iff_left W, add_zero, hWa]; exact hWx
          have hac : a < coreBound := by rw [← add_lt_add_iff_left W, hWa]; exact hxb
          have hsh := hX.mul_nat_shift hR k ha0 hac.le
          rw [hWa] at hsh
          exact coreBound_min1_of hR a hac (hsh.1.1 h1b)
        exact ⟨iff_of_false (hno_base _ hgy_gt.le) (hno_base y hy_ge),
          iff_of_false (fun h2 => hno_base _ hgy_gt.le (rows2_rows1 hR h2))
            (fun h2 => hno_base y hy_ge (rows2_rows1 hR h2))⟩
    · exact absurd (hxy.trans hyb) hxb
    · simp only [g, if_neg hxb, if_neg hyb]
      have hxge : base ≤ x := not_lt.1 hxb
      have hyge : base ≤ y := not_lt.1 hyb
      let a := x - base
      let b := y - base
      have hxa : base + a = x := Ordinal.add_sub_cancel_of_le hxge
      have hyb_eq : base + b = y := Ordinal.add_sub_cancel_of_le hyge
      have hab : a < b := by rw [← add_lt_add_iff_left base, hxa, hyb_eq]; exact hxy
      have haD : a ∈ D := hDm x hx hxge
      have hbD : b ∈ D := hDm y hy hyge
      have hpab : p a < p b := (hp_pres.2.1 a haD b hbD).2 hab
      have hpbc : p b < coreBound := hp_lt b hbD
      rcases eq_zero_or_pos a with ha0 | ha_pos
      · have hx_eq : x = base := by rw [← hxa, ha0, add_zero]
        have hb_pos : 0 < b := ha0 ▸ hab
        have hpb_pos : 0 < p b := by rw [← hp0, ← ha0]; exact hpab
        change (rows 1 (X * ω + p a) (X * ω + p b) ↔ rows 1 x y) ∧
          (rows 2 (X * ω + p a) (X * ω + p b) ↔ rows 2 x y)
        rw [ha0, hp0, add_zero, hx_eq, ← hyb_eq]
        have hshW0 := hX.mul_nat_shift hR k coreBound_pos (le_self_add : coreBound ≤ coreBound + b)
        have h1_lhs : rows 1 (X * ω) (X * ω + p b) :=
          hX.mul_omega_rowOne_all hR hXc le_self_add
        have h1_rhs : rows 1 base (base + b) := by
          rw [show base + b = W + (coreBound + b) by simp [base, add_assoc]]
          exact hshW0.1.2 (coreBound_rowOne_all hR le_self_add)
        have h2_lhs : ¬ rows 2 (X * ω) (X * ω + p b) :=
          ShiftWall.mul_omega_no_target_lt_coreBound hR hX hXc (lt_add_pos _ hpb_pos)
            ((add_lt_add_iff_left _).2 hpbc)
        have h2_rhs : ¬ rows 2 base (base + b) := by
          rw [show base + b = W + (coreBound + b) by simp [base, add_assoc]]
          exact fun h2 => not_rowTwo_from_coreBound hR (lt_add_pos coreBound hb_pos) (hshW0.2.1 h2)
        exact ⟨iff_of_true h1_lhs h1_rhs, iff_of_false h2_lhs h2_rhs⟩
      · have hpa_pos : 0 < p a := by
          rw [← hp0]
          exact (hp_pres.2.1 0 hD0 a haD).2 ha_pos
        have hshB := ShiftWall.mul_omega_block_shift hR hX hXc hpa_pos hpab.le hpbc
        have hshBase := hbase_wall.shift hR ha_pos hab.le
        have hp1 : rows 1 (p a) (p b) ↔ rows 1 a b := by
          rw [(RnWilken313.agree hR).1]
          exact hp_pres.2.2.1 a haD b hbD
        have hp2 : rows 2 (p a) (p b) ↔ rows 2 a b := by
          rw [(RnWilken313.agree hR).2]
          exact hp_pres.2.2.2 a haD b hbD
        change (rows 1 (X * ω + p a) (X * ω + p b) ↔ rows 1 x y) ∧
          (rows 2 (X * ω + p a) (X * ω + p b) ↔ rows 2 x y)
        rw [← hxa, ← hyb_eq]
        exact ⟨(hshB.1.trans hp1).trans hshBase.1.symm,
          (hshB.2.trans hp2).trans hshBase.2.symm⟩
  exact ⟨g, hg_lt, hg_inv, mk_preservesPattern hR hg_lt_pres hg_rel⟩

/-- **Unique proper `<₂`-predecessor of `X * ω + coreBound`:** for `ShiftWall rows X` with
`coreBound * 2 ≤ X`, the only proper `<₂`-predecessor of `X * ω + coreBound` is `X * ω`. -/
theorem ShiftWall.mul_omega_add_coreBound_unique_pred (hR : presents (· ≤ 2) false rows) {X : Ord}
    (hX : ShiftWall rows X) (hX2 : coreBound * 2 ≤ X) {u : Ord}
    (hu : u < X * ω + coreBound) :
    rows 2 u (X * ω + coreBound) ↔ u = X * ω := by
  have hXc : coreBound ≤ X := coreBound_le_of_mul_two_le hX2
  have hX0 : 0 < X := coreBound_pos.trans_le hXc
  constructor
  · intro h2
    rcases lt_trichotomy u (X * ω) with hlt | rfl | hgt
    · exact absurd h2 (hX.mul_omega_no_rowTwo_crossing hR hX0 hlt le_self_add)
    · rfl
    · let a := u - X * ω
      have hua : X * ω + a = u := Ordinal.add_sub_cancel_of_le hgt.le
      have ha0 : 0 < a := by rw [← add_lt_add_iff_left (X * ω), add_zero, hua]; exact hgt
      have hac : a < coreBound := by rw [← add_lt_add_iff_left (X * ω), hua]; exact hu
      have h1 : rows 1 (X * ω + a) (X * ω + coreBound) := rows2_rows1 hR (hua.symm ▸ h2)
      exact absurd h1 (block_no_rowOne_above_top hR
        (fun hp hpq hq => (ShiftWall.mul_omega_block_shift hR hX hXc hp hpq hq).1) ha0 hac le_rfl)
  · rintro rfl
    exact ShiftWall.mul_omega_rowTwo_add_coreBound hR hX hX2

/-- **No proper `<₁`-successor of `X * ω + coreBound`:** for `ShiftWall rows X` with
`coreBound * 2 ≤ X`, `∀ z > X * ω + coreBound, ¬ rows 1 (X * ω + coreBound) z`. -/
theorem ShiftWall.mul_omega_add_coreBound_not_rowOne (hR : presents (· ≤ 2) false rows) {X : Ord}
    (hX : ShiftWall rows X) (hX2 : coreBound * 2 ≤ X) {z : Ord}
    (hz : X * ω + coreBound < z) :
    ¬ rows 1 (X * ω + coreBound) z := by
  have hXc : coreBound ≤ X := coreBound_le_of_mul_two_le hX2
  intro h1
  rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection] at h1
  let F : Finset Ord := {X * ω, X * ω + coreBound}
  have hF : ∀ x ∈ F, x < z := by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (lt_add_pos _ coreBound_pos).trans hz
    · exact hz
  obtain ⟨f, hmaps, hfix, hpres⟩ := h1.2 F hF
  have hL_in : X * ω ∈ F := by simp [F]
  have hT_in : X * ω + coreBound ∈ F := by simp [F]
  have hfT_lt : f (X * ω + coreBound) < X * ω + coreBound := hmaps _ hT_in
  have hfL : f (X * ω) = X * ω := hfix _ hL_in (lt_add_pos _ coreBound_pos)
  have hL_lt : X * ω < f (X * ω + coreBound) := by
    have hlt := (hpres.2.1 _ hL_in _ hT_in).2 (lt_add_pos _ coreBound_pos)
    rwa [hfL] at hlt
  have h2 : rows 2 (X * ω) (f (X * ω + coreBound)) := by
    have hr := (hpres.2.2.2 _ hL_in _ hT_in).2
      ((RnWilken313.agree hR).2 ▸ ShiftWall.mul_omega_rowTwo_add_coreBound hR hX hX2)
    rw [hfL, ← (RnWilken313.agree hR).2] at hr
    exact hr
  exact ShiftWall.mul_omega_no_target_lt_coreBound hR hX hXc hL_lt hfT_lt h2

/-! ### 3. Instantiation at `Lw1 = coreBound * ω ^ (ω + 1)` and Pure-`R₃` transfer (II-7) -/

/-- `Lw1 = coreBound * ω ^ (ω + 1)` reaches every `y ≥ Lw1` in row 1. -/
theorem Lw1_rowOne_all (hR : presents (· ≤ 2) false rows) {y : Ord} (hy : Lw1 ≤ y) :
    rows 1 Lw1 y := by
  rw [← W0_mul_omega_eq] at hy ⊢
  exact (W0_shiftWall hR).mul_omega_rowOne_all hR coreBound_le_W0 hy

/-- `Lw1 = coreBound * ω ^ (ω + 1)` has no proper `<₂`-predecessor and no `<₂`-edge crosses it. -/
theorem Lw1_no_rowTwo_crossing (hR : presents (· ≤ 2) false rows) {u z : Ord}
    (hu : u < Lw1) (hz : Lw1 ≤ z) : ¬ rows 2 u z := by
  rw [← W0_mul_omega_eq] at hu hz
  exact (W0_shiftWall hR).mul_omega_no_rowTwo_crossing hR W0_pos hu hz

/-- **First `<₂`-target at level `ω + 1`:**
`rows 2 (coreBound * ω ^ (ω + 1)) (coreBound * (ω ^ (ω + 1) + 1))`. -/
theorem Lw1_rowTwo_add_coreBound (hR : presents (· ≤ 2) false rows) :
    rows 2 Lw1 (Lw1 + coreBound) := by
  rw [← W0_mul_omega_eq]
  exact ShiftWall.mul_omega_rowTwo_add_coreBound hR (W0_shiftWall hR) coreBound_mul_two_le_W0

/-- `Lw1` is the unique proper `<₂`-predecessor of `Lw1 + coreBound`. -/
theorem Lw1_add_coreBound_unique_pred (hR : presents (· ≤ 2) false rows) {u : Ord}
    (hu : u < Lw1 + coreBound) :
    rows 2 u (Lw1 + coreBound) ↔ u = Lw1 := by
  rw [← W0_mul_omega_eq] at hu ⊢
  exact ShiftWall.mul_omega_add_coreBound_unique_pred hR (W0_shiftWall hR) coreBound_mul_two_le_W0 hu

/-- `Lw1 + coreBound` has no proper `<₁`-successor in all of `Ord`. -/
theorem Lw1_add_coreBound_not_rowOne (hR : presents (· ≤ 2) false rows) {z : Ord}
    (hz : Lw1 + coreBound < z) :
    ¬ rows 1 (Lw1 + coreBound) z := by
  rw [← W0_mul_omega_eq] at hz ⊢
  exact ShiftWall.mul_omega_add_coreBound_not_rowOne hR (W0_shiftWall hR) coreBound_mul_two_le_W0 hz

/-- `(Lw1, Lw1 + coreBound)` shifts isomorphically to `(0, coreBound)`. -/
theorem Lw1_block_shift (hR : presents (· ≤ 2) false rows) {a b : Ord}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < coreBound) :
    (rows 1 (Lw1 + a) (Lw1 + b) ↔ rows 1 a b) ∧
    (rows 2 (Lw1 + a) (Lw1 + b) ↔ rows 2 a b) := by
  rw [← W0_mul_omega_eq]
  exact ShiftWall.mul_omega_block_shift hR (W0_shiftWall hR) coreBound_le_W0 ha hab hb

/-- **Pure-`R₂` cofinal-`<₂`-predecessor bound past `coreBound * (ω ^ (ω + 1) + 1)`:**
every `y > 0` with cofinal `<₂`-predecessors in canonical pure `R₂` (`S2`) satisfies
`Lw1 + coreBound < y`. -/
theorem Lw1_add_coreBound_lt_of_cofinal_rowTwo {y : Ord} (hy0 : 0 < y)
    (hcof : ∀ q < y, ∃ x, q < x ∧ x < y ∧ S2 2 x y) :
    Lw1 + coreBound < y := by
  by_contra hle
  have hy_le : y ≤ Lw1 + coreBound := not_lt.1 hle
  rcases hy_le.eq_or_lt with rfl | hy_lt
  · obtain ⟨x, hxgt, hxlt, hx2⟩ := hcof Lw1 (lt_add_pos Lw1 coreBound_pos)
    exact hxgt.ne' ((Lw1_add_coreBound_unique_pred S2_presents hxlt).1 hx2)
  · rcases lt_trichotomy y Lw1 with hyL | rfl | hLy
    · rw [← W0_mul_omega_eq] at hyL
      obtain ⟨k, hky, hyk⟩ := exists_block_of_lt_mul_omega hyL
      rcases hky.eq_or_lt with rfl | hky_lt
      · rcases eq_or_ne k 0 with rfl | hk0
        · simp at hy0
        · obtain ⟨x, -, hxlt, hx2⟩ := hcof 0 hy0
          have hlim := RnAllRowCore313.strict_row_target_isLimit S2_presents
            (by decide : 2 ≤ 2) le_rfl (by decide : 2 ≤ 2) hxlt hx2
          have hsucc : W0 * (k : Ord) = Order.succ (W0 * ((k - 1 : ℕ) : Ord) + Mw) := by
            have hk1 : (k : Ord) = ((k - 1 : ℕ) : Ord) + 1 := by
              exact_mod_cast (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)).symm
            rw [hk1, mul_add_one, show W0 * ((k - 1 : ℕ) : Ord) + W0 =
              W0 * ((k - 1 : ℕ) : Ord) + Mw + 1 by rw [W0, add_assoc], Order.succ_eq_add_one]
          rw [hsucc] at hlim
          exact Order.not_isSuccLimit_succ _ hlim
      · let y' := y - W0 * (k : Ord)
        have hy_eq : W0 * (k : Ord) + y' = y := Ordinal.add_sub_cancel_of_le hky_lt.le
        have hy'0 : 0 < y' := by
          rw [← add_lt_add_iff_left (W0 * (k : Ord)), add_zero, hy_eq]; exact hky_lt
        have hy'_lt : y' < W0 := by
          rw [← add_lt_add_iff_left (W0 * (k : Ord)), hy_eq, ← mul_add_one, ← Nat.cast_succ]
          exact hyk
        have hcof' : ∀ q < y', ∃ x', q < x' ∧ x' < y' ∧ S2 2 x' y' := by
          intro q hq
          have hqlt : W0 * (k : Ord) + q < W0 * (k : Ord) + y' :=
            (add_lt_add_iff_left _).2 hq
          rw [hy_eq] at hqlt
          obtain ⟨x, hxgt, hxlt, hx2⟩ := hcof (W0 * (k : Ord) + q) hqlt
          let x' := x - W0 * (k : Ord)
          have hx_eq : W0 * (k : Ord) + x' = x :=
            Ordinal.add_sub_cancel_of_le (le_self_add.trans hxgt.le)
          have hqx : q < x' := by rw [← add_lt_add_iff_left (W0 * (k : Ord)), hx_eq]; exact hxgt
          have hxy : x' < y' := by
            rw [← add_lt_add_iff_left (W0 * (k : Ord)), hx_eq, hy_eq]; exact hxlt
          have hx'0 : 0 < x' := lt_of_le_of_lt zero_le hqx
          rw [← hx_eq, ← hy_eq] at hx2
          exact ⟨x', hqx, hxy, (W0_mul_nat_shift S2_presents k hx'0 hxy.le).2.1 hx2⟩
        exact (Mw_add_one_lt_of_cofinal_rowTwo hy'0 hcof').not_ge hy'_lt.le
    · obtain ⟨x, -, hxlt, hx2⟩ := hcof 0 Lw1_pos
      exact Lw1_no_rowTwo_crossing S2_presents hxlt le_rfl hx2
    · let b := y - Lw1
      have hyb : Lw1 + b = y := Ordinal.add_sub_cancel_of_le hLy.le
      have hb0 : 0 < b := by rw [← add_lt_add_iff_left Lw1, add_zero, hyb]; exact hLy
      have hbc : b < coreBound := by rw [← add_lt_add_iff_left Lw1, hyb]; exact hy_lt
      have hbcof : ∀ q < b, ∃ a, q < a ∧ a < b ∧ S2 2 a b := by
        intro q hqb
        have hqlt : Lw1 + q < y := by rw [← hyb]; exact (add_lt_add_iff_left Lw1).2 hqb
        obtain ⟨x, hxgt, hxlt, hx2⟩ := hcof (Lw1 + q) hqlt
        let a := x - Lw1
        have hxa : Lw1 + a = x := Ordinal.add_sub_cancel_of_le (le_self_add.trans hxgt.le)
        have hqa : q < a := by rw [← add_lt_add_iff_left Lw1, hxa]; exact hxgt
        have hab : a < b := by rw [← add_lt_add_iff_left Lw1, hxa, hyb]; exact hxlt
        have ha0 : 0 < a := lt_of_le_of_lt zero_le hqa
        rw [← hxa, ← hyb] at hx2
        exact ⟨a, hqa, hab, (Lw1_block_shift S2_presents ha0 hab.le hbc).2.1 hx2⟩
      exact (coreBound_lt_of_cofinal_rowTwo hb0 hbcof).not_ge hbc.le

/-- **Pure-`R₃` `<₃`-source bound past `coreBound * (ω ^ (ω + 1) + 1)` (Lineages II-7):**
in every pure-`R₃` presentation `R`, every proper `<₃`-source `a` satisfies
`coreBound * (ω ^ (ω + 1) + 1) < a`. -/
theorem Lw1_add_coreBound_lt_third_source {R : Rows} (hR : presents (· ≤ 3) false R)
    {a c : Ord} (hac : a < c) (h : R 3 a c) :
    Lw1 + coreBound < a := by
  have hge : Order.succ (Lw1 + coreBound) ≤ a := by
    apply third_source_ge_of_pureR2 hR _ hac h
    intro b hblim hb
    obtain ⟨y, hy0, hyb, hycof⟩ := hb 0 hblim.bot_lt
    exact Order.succ_le_of_lt ((Lw1_add_coreBound_lt_of_cofinal_rowTwo hy0 hycof).trans hyb)
  exact (Order.lt_succ _).trans_le hge

/-- No `<₃`-target lies at or below `Order.succ (Lw1 + coreBound)`. -/
theorem rowTargets3_above_Lw1_add_coreBound {R : Rows} (hR : presents (· ≤ 3) false R) :
    RowTargetsAbove R 3 (Order.succ (Lw1 + coreBound)) := fun _ _ hac h =>
  Order.succ_le_of_lt ((Lw1_add_coreBound_lt_third_source hR hac h).trans hac)

/-- **Pure-`R₃` / pure-`R₂` agreement through `Order.succ (coreBound * (ω ^ (ω + 1) + 1))` (II-7).** -/
theorem agreement_through_succ_Lw1_add_coreBound {R : Rows} (hR : presents (· ≤ 3) false R) :
    ∀ b, b ≤ Order.succ (Lw1 + coreBound) → ∀ k, k ≤ 2 → ∀ a, (R k a b ↔ S2 k a b) :=
  lower_two_agreement_of_rowTargets hR (rowTargets3_above_Lw1_add_coreBound hR)

/-- **First `ω + 1` `<₂`-pair in every pure-`R₃` presentation (II-7):**
`R 2 (coreBound * ω ^ (ω + 1)) (coreBound * (ω ^ (ω + 1) + 1))`. -/
theorem Lw1_first_pair_in_R3 {R : Rows} (hR : presents (· ≤ 3) false R) :
    R 2 Lw1 (Lw1 + coreBound) :=
  (agreement_through_succ_Lw1_add_coreBound hR _ (Order.le_succ _) 2 le_rfl _).2
    (Lw1_rowTwo_add_coreBound S2_presents)

/-- **`Lw1 + coreBound` has no proper `<₁`-successor in any pure-`R₃` presentation (II-7).** -/
theorem Lw1_add_coreBound_not_rowOne_in_R3 {R : Rows} (hR : presents (· ≤ 3) false R) {z : Ord}
    (hz : Lw1 + coreBound < z) :
    ¬ R 1 (Lw1 + coreBound) z := by
  intro h1
  have hsle : Order.succ (Lw1 + coreBound) ≤ z := Order.succ_le_of_lt hz
  have h1' : R 1 (Lw1 + coreBound) (Order.succ (Lw1 + coreBound)) :=
    rowOne_between hR (by decide) (Order.le_succ _) hsle h1
  exact Lw1_add_coreBound_not_rowOne S2_presents (Order.lt_succ _)
    ((agreement_through_succ_Lw1_add_coreBound hR _ le_rfl 1 (by decide) _).1 h1')

/-- **Every `k`-th shifted `ω`-fork, limit target, and `P₃` configuration holds in every
pure-`R₃` presentation (II-7).** -/
theorem shifted_omega_fork_and_P3_in_R3 {R : Rows} (hR : presents (· ≤ 3) false R) (k : ℕ) :
    (∀ j : ℕ, R 2 (W0 * (k : Ord) + Lw) (W0 * (k : Ord) + B (j + 1))) ∧
    R 2 (W0 * (k : Ord) + Lw) (W0 * (k : Ord) + Mw) ∧
    R 1 (W0 * (k : Ord) + Mw) (W0 * (k : Ord) + W0) := by
  have hW0k_le : W0 * (k : Ord) + W0 ≤ Order.succ (Lw1 + coreBound) := by
    have h1 : W0 * (k : Ord) + W0 = W0 * ((k + 1 : ℕ) : Ord) := by rw [Nat.cast_succ, mul_add_one]
    rw [h1]
    have h2 : W0 * ((k + 1 : ℕ) : Ord) < Lw1 := by
      rw [← W0_mul_omega_eq]; exact mul_nat_lt_mul_omega W0_pos (k + 1)
    exact h2.le.trans (le_self_add.trans (Order.le_succ _))
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have hle : W0 * (k : Ord) + B (j + 1) ≤ Order.succ (Lw1 + coreBound) :=
      ((add_le_add_iff_left _).2 ((B_lt_Mw (j + 1)).le.trans (lt_add_one Mw).le)).trans hW0k_le
    exact (agreement_through_succ_Lw1_add_coreBound hR _ hle 2 le_rfl _).2
      (shifted_omega_fork S2_presents k j)
  · have hle : W0 * (k : Ord) + Mw ≤ Order.succ (Lw1 + coreBound) :=
      ((add_le_add_iff_left _).2 (lt_add_one Mw).le).trans hW0k_le
    exact (agreement_through_succ_Lw1_add_coreBound hR _ hle 2 le_rfl _).2
      (shifted_P3_sharp S2_presents k).1
  · exact (agreement_through_succ_Lw1_add_coreBound hR _ hW0k_le 1 (by decide) _).2
      (shifted_P3_sharp S2_presents k).2.1

end LogicUnity.CrossRepo.RnBeyondCoreShiftWall

#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.no_linked_P3_below_Lw
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.Lw_not_rowTwo_above_Mw
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.Lw_targets_iff
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.W0_shiftWall
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.W0_shift
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.W0_mul_nat_shiftWall
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.W0_mul_nat_shift
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.shifted_omega_fork
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.shifted_P3_sharp
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.ShiftWall.mul_omega_no_target_lt_coreBound
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.ShiftWall.mul_omega_block_shift
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.ShiftWall.mul_omega_rowTwo_add_coreBound
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.ShiftWall.mul_omega_add_coreBound_unique_pred
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.ShiftWall.mul_omega_add_coreBound_not_rowOne
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.W0_mul_omega_eq
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.Lw1_rowOne_all
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.Lw1_rowTwo_add_coreBound
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.Lw1_add_coreBound_unique_pred
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.Lw1_add_coreBound_not_rowOne
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.Lw1_add_coreBound_lt_of_cofinal_rowTwo
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.Lw1_add_coreBound_lt_third_source
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.agreement_through_succ_Lw1_add_coreBound
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.Lw1_first_pair_in_R3
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.Lw1_add_coreBound_not_rowOne_in_R3
#print axioms LogicUnity.CrossRepo.RnBeyondCoreShiftWall.shifted_omega_fork_and_P3_in_R3
