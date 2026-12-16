import LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega
import LogicUnity.CrossRepo.R3FirstLaws

/-!
# RnBeyondCoreOmegaFork: Beyond-Core `ω`-Branch `<₂`-Fork at `coreBound · ω^ω`, Limit Target `coreBound · (ω^ω + ω)`, Sharp `P₃` Reach, and Pure-`R₃` Transfer (II-7)

Extends `RnBeyondCoreOmegaPowOmega` (A-R1094) unconditionally in pure `R₂` (`presents (· ≤ 2) false rows`)
and pure `R₃` (`presents (· ≤ 3) false R`, Lineages II-7) through
`Mw + 1 = coreBound * (ω ^ ω + ω) + 1`:

1. **Row-1 reach and infinite `<₂`-fork at `Lw := coreBound * ω ^ ω`:**
   * `Lw_rowOne_all`: `∀ y ≥ Lw, rows 1 Lw y`.
   * `Lw_rowTwo_B`: `∀ k : ℕ, rows 2 Lw (coreBound * (ω ^ ω + (k + 1)))`.
   * `B_succ_unique_pred` & `B_succ_not_rowOne`: each `B (k + 1) = coreBound * (ω ^ ω + (k + 1))`
     has `Lw` as its unique proper `<₂`-predecessor and no proper `<₁`-successor.
   * `B_block_shift`: each open block `(B k, B (k + 1))` shifts isomorphically to `(0, coreBound)`.

2. **First beyond-core `<₂`-limit target and sharp `P₃` at `Mw := coreBound * (ω ^ ω + ω)`:**
   * `Lw_rowTwo_Mw`: `rows 2 Lw Mw` (via `R3FirstLaws.rowTwo_closed`).
   * `Lw_targets_le_Mw`: for `Lw < y ≤ Mw`,
     `rows 2 Lw y ↔ (∃ k : ℕ, y = coreBound * (ω ^ ω + (k + 1))) ∨ y = Mw`.
   * `Mw_unique_pred`: `Mw` has `Lw` as its unique proper `<₂`-predecessor.
   * `Mw_rowOne_succ` & `Mw_not_rowOne_above_succ`: **`rows 1 Mw (Mw + 1)`** and
     **`∀ z > Mw + 1, ¬ rows 1 Mw z`**. Thus `Lw <₂ Mw <₁ Mw + 1` is the first beyond-core
     `P₃` configuration and `Mw`'s exact `<₁`-reach is `Mw + 1`.

3. **Pure-`R₃` transfer (Lineages II-7):**
   * `Mw_add_one_lt_of_cofinal_rowTwo`: every `y > 0` with cofinal `<₂`-predecessors in `S2`
     satisfies `coreBound * (ω ^ ω + ω) + 1 < y`.
   * `Mw_add_one_lt_third_source`: in every `presents (· ≤ 3) false R`, every proper `<₃`-source
     satisfies `coreBound * (ω ^ ω + ω) + 1 < a`.
   * `agreement_through_Mw_add_two`: rows `0, 1, 2` of every pure-`R₃` presentation agree with
     canonical pure `R₂` at every target `≤ coreBound * (ω ^ ω + ω) + 2`.
   * `omega_fork_in_R3`, `limit_target_in_R3`, `first_beyond_core_P3_in_R3`,
     `Mw_not_rowOne_above_succ_in_R3`: full transfer of the infinite fork, limit `<₂`-target,
     and sharp `P₃` reach to every pure-`R₃` presentation.
-/

namespace LogicUnity.CrossRepo.RnBeyondCoreOmegaFork

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open Alexander313.Wilken.PureRelations (R1_iff_finiteReflection R2_of_finiteExtensionReflection
  PreservesPattern)
open LogicUnity.CrossRepo.R3FirstReduct
open LogicUnity.CrossRepo.R3FirstLaws (rowTwo_closed)
open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents third_source_ge_of_pureR2)
open LogicUnity.CrossRepo.R3CoreAgreement (coreBound_min1 coreBound_lt_of_cofinal_rowTwo)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 rows1_congr rows1_trans mem_canonicalRange_iff
  canonicalRange_two_eq)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le rows_refl rows2_rows1
  hardWall_zero shift_row not_rows1_succ)
open LogicUnity.CrossRepo.RnAnFamily (rows1_between)
open LogicUnity.CrossRepo.RnUnmarkedCore313 (unmarkedMaxima unmarkedMaxima_cofinal_coreBound
  add_lt_coreBound_of_hardWall)
open LogicUnity.CrossRepo.RnBeyondCore (coreBound_pos coreBound_min1_of rows2_trans
  hardWall_add_one coreBound_rowOne_all not_rowTwo_from_coreBound)
open LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega (ShiftWall shift_of_const_on
  exists_mul_nat_lt_of_lt_mul_omega mul_nat_lt_mul_omega
  L T L_zero T_zero L_succ_eq T_succ_eq coreBound_le_T T_pos L_pos
  T_mul_omega_eq_L_succ T_lt_L_succ T_strictMono L_lt_mul_omega_pow_omega
  T_lt_mul_omega_pow_omega exists_T_gt_of_lt_omega_pow_omega T_eq_L_add
  T_shiftWall T_shift L_rowOne_all L_rowTwo_targets_iff L_rowTwo_branch
  L_target_unique_pred L_target_not_rowOne
  no_rowTwo_pred_coreBound_mul_omega_pow_omega
  coreBound_mul_omega_pow_omega_lt_of_cofinal_rowTwo)
open scoped Ordinal

variable {rows : Rows}

/-! ### 0. Definitions and basic ordinal arithmetic -/

/-- The limit level `L_ω := coreBound * ω ^ ω`. -/
noncomputable def Lw : Ord := coreBound * ω ^ ω

/-- The `k`-th block boundary `B k := coreBound * ω ^ ω + coreBound * k`. -/
noncomputable def B (k : ℕ) : Ord := Lw + coreBound * (k : Ord)

/-- The first beyond-core `<₂`-limit target `M_ω := coreBound * ω ^ ω + coreBound * ω`. -/
noncomputable def Mw : Ord := Lw + coreBound * ω

private theorem one_lt_coreBound : (1 : Ord) < coreBound := by
  simpa using RnBeyondCore.hardWall_lt_coreBound S2_presents
    (hardWall_add_one S2_presents (hardWall_zero S2_presents))

private theorem lt_add_pos (a : Ord) {b : Ord} (hb : 0 < b) : a < a + b := by
  simpa using (add_lt_add_iff_left a).2 hb

private theorem sub_lt_of_lt_add' {a b c : Ord} (hab : a ≤ b) (hbc : b < a + c) : b - a < c := by
  rwa [← add_lt_add_iff_left a, Ordinal.add_sub_cancel_of_le hab]

theorem Lw_pos : (0 : Ord) < Lw :=
  mul_pos coreBound_pos (opow_pos ω omega0_pos)

theorem B_zero : B 0 = Lw := by simp [B]

theorem B_succ (k : ℕ) : B (k + 1) = B k + coreBound := by
  simp only [B, Nat.cast_succ, mul_add_one, add_assoc]

theorem B_eq_mul (k : ℕ) : B k = coreBound * (ω ^ ω + (k : Ord)) := by
  simp only [B, Lw, mul_add]

theorem Mw_eq_mul : Mw = coreBound * (ω ^ ω + ω) := by
  simp only [Mw, Lw, mul_add]

theorem B_strictMono : StrictMono B :=
  strictMono_nat_of_lt_succ fun k => by rw [B_succ]; exact lt_add_pos _ coreBound_pos

theorem Lw_le_B (k : ℕ) : Lw ≤ B k := le_self_add

theorem B_lt_Mw (k : ℕ) : B k < Mw :=
  (add_lt_add_iff_left Lw).2 (mul_nat_lt_mul_omega coreBound_pos k)

theorem Lw_lt_Mw : Lw < Mw := by rw [← B_zero]; exact B_lt_Mw 0

theorem Mw_isSuccLimit : Order.IsSuccLimit Mw := by
  have hlim : Order.IsSuccLimit (coreBound * ω) :=
    isSuccLimit_mul_right coreBound_pos isSuccLimit_omega0
  rw [Mw]
  refine ⟨not_isMin_iff.2 ⟨0, Lw_pos.trans_le le_self_add⟩, fun a ha => ?_⟩
  rcases lt_or_ge a Lw with haL | hLa
  · exact ha.2 haL (lt_add_pos Lw (mul_pos coreBound_pos omega0_pos))
  · have hsub : a - Lw < coreBound * ω := sub_lt_of_lt_add' hLa ha.lt
    have hsucc : a - Lw + 1 < coreBound * ω := by
      rw [← Order.succ_eq_add_one]; exact hlim.succ_lt hsub
    have hmid : a < Lw + (a - Lw + 1) := by
      rw [← add_assoc, Ordinal.add_sub_cancel_of_le hLa]; exact lt_add_one a
    exact ha.2 hmid ((add_lt_add_iff_left Lw).2 hsucc)

theorem exists_B_gt_of_lt_Mw {x : Ord} (hx : x < Mw) : ∃ k : ℕ, x < B k := by
  rcases lt_or_ge x Lw with hxL | hLx
  · exact ⟨0, by rwa [B_zero]⟩
  · have hsub : x - Lw < coreBound * ω := sub_lt_of_lt_add' hLx hx
    obtain ⟨k, hk⟩ := exists_mul_nat_lt_of_lt_mul_omega hsub
    refine ⟨k, ?_⟩
    rw [← Ordinal.add_sub_cancel_of_le hLx]
    exact (add_lt_add_iff_left Lw).2 hk

private theorem block_no_rowOne_above (hR : presents (· ≤ 2) false rows) {base a z : Ord}
    (hsh : ∀ {p q}, 0 < p → p ≤ q → q < coreBound →
      (rows 1 (base + p) (base + q) ↔ rows 1 p q))
    (ha0 : 0 < a) (hac : a < coreBound) (hz : base + coreBound ≤ z) :
    ¬ rows 1 (base + a) z := by
  obtain ⟨H, hHmem, haH⟩ := unmarkedMaxima_cofinal_coreBound hac
  have hH_wall : HardWall rows H := by
    have hH' : H ∈ canonicalRange 2 := by rwa [canonicalRange_two_eq]
    exact ((mem_canonicalRange_iff hR).1 hH').2
  have hH1_lt : H + 1 < coreBound := add_lt_coreBound_of_hardWall hHmem one_lt_coreBound
  have hno : ¬ rows 1 a (H + 1) := hH_wall a haH (H + 1) (lt_add_one H)
  have hnoB : ¬ rows 1 (base + a) (base + (H + 1)) := by
    rwa [hsh ha0 (haH.trans (lt_add_one H).le) hH1_lt]
  intro h1
  exact hnoB (rows1_between hR ((add_le_add_iff_left base).2 (haH.trans (lt_add_one H).le))
    (((add_lt_add_iff_left base).2 hH1_lt).le.trans hz) h1)

private theorem decompose_blocks {base : Ord} :
    ∀ (m : ℕ) {x : Ord}, base < x → x ≤ base + coreBound * (m : Ord) →
      (∃ j : Fin m, x = base + coreBound * ((j.val + 1 : ℕ) : Ord)) ∨
      (∃ j : Fin m, ∃ a : Ord, 0 < a ∧ a < coreBound ∧ x = base + coreBound * (j.val : Ord) + a)
  | 0, x, hlt, hle => by simp at hle; exact absurd (hlt.trans_le hle) (lt_irrefl _)
  | m + 1, x, hlt, hle => by
    have hstep : base + coreBound * ((m + 1 : ℕ) : Ord) =
        base + coreBound * (m : Ord) + coreBound := by
      rw [Nat.cast_succ, mul_add_one, add_assoc]
    rcases le_or_gt x (base + coreBound * (m : Ord)) with h1 | h2
    · rcases decompose_blocks m hlt h1 with ⟨j, hj⟩ | ⟨j, a, ha0, hac, hxa⟩
      · exact Or.inl ⟨j.castSucc, hj⟩
      · exact Or.inr ⟨j.castSucc, a, ha0, hac, hxa⟩
    · rw [hstep] at hle
      rcases hle.eq_or_lt with rfl | hlt'
      · exact Or.inl ⟨⟨m, Nat.lt_succ_self m⟩, hstep.symm⟩
      · refine Or.inr ⟨⟨m, Nat.lt_succ_self m⟩, x - (base + coreBound * (m : Ord)), ?_, ?_, ?_⟩
        · rw [← add_lt_add_iff_left (base + coreBound * (m : Ord)), add_zero,
            Ordinal.add_sub_cancel_of_le h2.le]
          exact h2
        · exact sub_lt_of_lt_add' h2.le hlt'
        · exact (Ordinal.add_sub_cancel_of_le h2.le).symm

private theorem preservesPattern_of_lt (hR : presents (· ≤ 2) false rows)
    {F : Finset Ord} {f : Ord → Ord}
    (h : ∀ x ∈ F, ∀ y ∈ F, x < y →
      f x < f y ∧ (rows 1 (f x) (f y) ↔ rows 1 x y) ∧ (rows 2 (f x) (f y) ↔ rows 2 x y)) :
    PreservesPattern F f := by
  have hlt : ∀ x ∈ F, ∀ y ∈ F, f x < f y ↔ x < y := fun x hx y hy =>
    ⟨fun hlt' => by
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact hxy
      · exact absurd hlt' (lt_irrefl _)
      · exact absurd ((h y hy x hx hyx).1.trans hlt') (lt_irrefl _),
     fun hxy => (h x hx y hy hxy).1⟩
  refine ⟨fun x hx y hy => ?_, hlt, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · constructor
    · intro heq
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact absurd (h x hx y hy hxy).1 (by rw [heq]; exact lt_irrefl _)
      · rfl
      · exact absurd (h y hy x hx hyx).1 (by rw [heq]; exact lt_irrefl _)
    · rintro rfl; rfl
  · rw [← (RnWilken313.agree hR).1]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (h x hx y hy hxy).2.1
    · exact iff_of_true (rows_refl hR one_pos (by decide) _) (rows_refl hR one_pos (by decide) _)
    · exact iff_of_false
        (fun hr => (h y hy x hx hyx).1.not_ge (rows_le hR (by decide) hr))
        (fun hr => hyx.not_ge (rows_le hR (by decide) hr))
  · rw [← (RnWilken313.agree hR).2]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (h x hx y hy hxy).2.2
    · exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
    · exact iff_of_false
        (fun hr => (h y hy x hx hyx).1.not_ge (rows_le hR le_rfl hr))
        (fun hr => hyx.not_ge (rows_le hR le_rfl hr))

/-! ### 1. Block shift at `L n` and basic `Lw` laws -/

/-- Block shift for the `j`-th open block `(L n + coreBound * j, L n + coreBound * (j + 1))`
of `L n` (`n : ℕ`, `j : Fin n`), derived from the public theorems of `RnBeyondCoreOmegaPowOmega`. -/
theorem L_block_shift (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    ∀ (j : Fin n) {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
      (rows 1 (L n + coreBound * (j.val : Ord) + a) (L n + coreBound * (j.val : Ord) + b) ↔
        rows 1 a b) ∧
      (rows 2 (L n + coreBound * (j.val : Ord) + a) (L n + coreBound * (j.val : Ord) + b) ↔
        rows 2 a b) := by
  cases n with
  | zero => intro j; exact j.elim0
  | succ m =>
    have hstep : ∀ k (hk : k < m + 1),
        ∀ {a b : Ord}, 0 < a → a ≤ b → b < coreBound →
          (rows 1 (L (m + 1) + coreBound * (k : Ord) + a)
              (L (m + 1) + coreBound * (k : Ord) + b) ↔ rows 1 a b) ∧
          (rows 2 (L (m + 1) + coreBound * (k : Ord) + a)
              (L (m + 1) + coreBound * (k : Ord) + b) ↔ rows 2 a b) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk a b ha hab hb
        let base := L (m + 1) + coreBound * (k : Ord)
        have hbase_ge : L (m + 1) ≤ base := le_self_add
        have hno_above : ∀ {u z : Ord}, L (m + 1) < u → u ≤ base → base < z → ¬ rows 1 u z := by
          intro u z hLu hu hbz
          rcases decompose_blocks k hLu hu with ⟨i, rfl⟩ | ⟨i, c, hc0, hcc, rfl⟩
          · have hi_le : L (m + 1) + coreBound * ((i.val + 1 : ℕ) : Ord) ≤ base :=
              (add_le_add_iff_left _).2
                (mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt) coreBound_pos.le)
            have hi_lt : i.val < m + 1 := i.isLt.trans hk
            have heq : L (m + 1) + coreBound * ((i.val + 1 : ℕ) : Ord) =
                coreBound * (ω ^ ((m + 1 : ℕ) : Ord) + ((i.val + 1 : ℕ) : Ord)) := by
              rw [L_succ_eq, mul_add]
            rw [heq] at hi_le ⊢
            exact L_target_not_rowOne hR (m + 1) ⟨i.val, hi_lt⟩ (hi_le.trans_lt hbz)
          · have hi_lt : i.val < m + 1 := i.isLt.trans hk
            have htop_le : L (m + 1) + coreBound * (i.val : Ord) + coreBound ≤ base := by
              rw [add_assoc, ← mul_add_one, ← Nat.cast_succ]
              exact (add_le_add_iff_left _).2
                (mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt) coreBound_pos.le)
            exact block_no_rowOne_above hR (fun hp hpq hq => (ih i.val i.isLt hi_lt hp hpq hq).1)
              hc0 hcc (htop_le.trans hbz.le)
        refine shift_of_const_on hR ha hab fun u hu p q hbp hpb hbq hqb => ?_
        have hpt : p < base + coreBound := hpb.trans_lt ((add_lt_add_iff_left base).2 hb)
        have hqt : q < base + coreBound := hqb.trans_lt ((add_lt_add_iff_left base).2 hb)
        rcases lt_trichotomy u (L (m + 1)) with huL | rfl | hLu
        · have hLp : L (m + 1) ≤ p := hbase_ge.trans hbp.le
          have hLq : L (m + 1) ≤ q := hbase_ge.trans hbq.le
          rw [← T_mul_omega_eq_L_succ m] at huL hLp hLq
          exact ⟨(T_shiftWall hR m).mul_omega_const_lt hR (T_pos m) huL hLp hLq,
            iff_of_false ((T_shiftWall hR m).mul_omega_no_rowTwo_crossing hR (T_pos m) huL hLp)
              ((T_shiftWall hR m).mul_omega_no_rowTwo_crossing hR (T_pos m) huL hLq)⟩
        · have h1p := L_rowOne_all hR (m + 1) (hbase_ge.trans hbp.le)
          have h1q := L_rowOne_all hR (m + 1) (hbase_ge.trans hbq.le)
          have hnot2 : ∀ x, base < x → x < base + coreBound → ¬ rows 2 (L (m + 1)) x := by
            intro x hbx hxt h2x
            have hxL : L (m + 1) < x := hbase_ge.trans_lt hbx
            obtain ⟨i, hi⟩ := (L_rowTwo_targets_iff hR (m + 1) hxL).1 h2x
            rw [mul_add] at hi
            rcases lt_or_ge i.val k with hik | hki
            · have hle : L (m + 1) + coreBound * ((i.val + 1 : ℕ) : Ord) ≤ base :=
                (add_le_add_iff_left _).2
                  (mul_le_mul_of_nonneg_left (by exact_mod_cast hik) coreBound_pos.le)
              rw [L_succ_eq] at hle
              exact hbx.not_ge (hi.le.trans hle)
            · have hge : base + coreBound ≤ L (m + 1) + coreBound * ((i.val + 1 : ℕ) : Ord) := by
                simp only [base, add_assoc, ← mul_add_one, ← Nat.cast_succ]
                exact (add_le_add_iff_left _).2
                  (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ hki) coreBound_pos.le)
              rw [L_succ_eq] at hge
              exact hxt.not_ge (hge.trans hi.symm.le)
          exact ⟨iff_of_true h1p h1q, iff_of_false (hnot2 p hbp hpt) (hnot2 q hbq hqt)⟩
        · have np := hno_above hLu hu hbp
          have nq := hno_above hLu hu hbq
          exact ⟨iff_of_false np nq,
            iff_of_false (fun r => np (rows2_rows1 hR r)) (fun r => nq (rows2_rows1 hR r))⟩
    intro j a b ha hab hb
    exact hstep j.val j.isLt ha hab hb

private theorem L_below_const_and_no_rowTwo (hR : presents (· ≤ 2) false rows) (k : ℕ)
    {a : Ord} (ha : a < L k) :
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

private theorem L_no_rowOne_above_T (hR : presents (· ≤ 2) false rows) (k : ℕ)
    {u z : Ord} (hLu : L k < u) (huT : u ≤ T k) (hTz : T k < z) :
    ¬ rows 1 u z := by
  rw [T_eq_L_add k] at huT hTz
  rcases decompose_blocks k hLu huT with ⟨i, rfl⟩ | ⟨i, c, hc0, hcc, rfl⟩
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
    exact block_no_rowOne_above hR (fun hp hpq hq => (L_block_shift hR k i hp hpq hq).1)
      hc0 hcc (htop_le.trans hTz.le)

theorem Lw_const_lt (hR : presents (· ≤ 2) false rows) {u p q : Ord}
    (hu : u < Lw) (hp : Lw ≤ p) (hq : Lw ≤ q) :
    rows 1 u p ↔ rows 1 u q := by
  obtain ⟨n, hn⟩ := exists_T_gt_of_lt_omega_pow_omega hu
  have hTn : T n < Lw := T_lt_mul_omega_pow_omega n
  exact (T_shiftWall hR n u hn.le).1 p q (hTn.trans_le hp) (hTn.trans_le hq)

theorem Lw_no_rowTwo_crossing (hR : presents (· ≤ 2) false rows) {u z : Ord}
    (hu : u < Lw) (hz : Lw ≤ z) :
    ¬ rows 2 u z := by
  obtain ⟨n, hn⟩ := exists_T_gt_of_lt_omega_pow_omega hu
  exact (T_shiftWall hR n u hn.le).2 z ((T_lt_mul_omega_pow_omega n).trans_le hz)

private theorem finset_lt_T (F : Finset Ord) (hF : ∀ x ∈ F, x < Lw) :
    ∃ n : ℕ, ∀ x ∈ F, x < T n := by
  induction F using Finset.induction with
  | empty => exact ⟨0, fun _ h => absurd h (by simp)⟩
  | @insert a s _ ih =>
    obtain ⟨n1, hn1⟩ := exists_T_gt_of_lt_omega_pow_omega (hF a (Finset.mem_insert_self a s))
    obtain ⟨n2, hn2⟩ := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
    refine ⟨max n1 n2, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hn1.trans_le (T_strictMono.monotone (le_max_left n1 n2))
    · exact (hn2 x hx).trans_le (T_strictMono.monotone (le_max_right n1 n2))

/-- **`Lw = coreBound * ω ^ ω` reaches every `y ≥ Lw` in row 1.** -/
theorem Lw_rowOne_all (hR : presents (· ≤ 2) false rows) {y : Ord} (hy : Lw ≤ y) :
    rows 1 Lw y := by
  rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection]
  refine ⟨hy, fun F hF => ?_⟩
  obtain ⟨n, hn⟩ := finset_lt_T (F.filter (· < Lw)) (fun x hx => (Finset.mem_filter.1 hx).2)
  have hL1 : rows 1 (L (n + 1)) y :=
    L_rowOne_all hR (n + 1) ((L_lt_mul_omega_pow_omega (n + 1)).le.trans hy)
  rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection] at hL1
  obtain ⟨f, hmaps, hfix, hpres⟩ := hL1.2 F hF
  refine ⟨f, fun x hx => (hmaps x hx).trans (L_lt_mul_omega_pow_omega (n + 1)),
    fun x hx hxL => hfix x hx ((hn x (Finset.mem_filter.2 ⟨hx, hxL⟩)).trans (T_lt_L_succ n)), hpres⟩

/-- Uniform `noShort` above `Lw` via `RnSignedCovering313.cofinal`. -/
theorem noShort_above_Lw (hR : presents (· ≤ 2) false rows) {base d : Ord}
    (hbd : base < d) (hdt : d < base + coreBound)
    (hC : ∀ u ≤ base, ∀ p q, base < p → p < d → base < q → q < d →
      (rows 1 u p ↔ rows 1 u q) ∧ (rows 2 u p ↔ rows 2 u q)) :
    ¬ rows 2 Lw d := by
  intro h2
  let δ := d - base
  have hbd_eq : base + δ = d := Ordinal.add_sub_cancel_of_le hbd.le
  have hδ_lt : δ < coreBound := by
    rw [← add_lt_add_iff_left base, hbd_eq]; exact hdt
  obtain ⟨H, hHmem, hδH⟩ := unmarkedMaxima_cofinal_coreBound hδ_lt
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
      ⟨H, by rw [canonicalRange_two_eq]; exact ⟨c, hc, hHc⟩⟩
  have h1_mem : (1 : Ord) ∈ unmarkedMaxima := by
    rw [← canonicalRange_two_eq]
    exact (mem_canonicalRange_iff hR).2
      ⟨one_lt_coreBound, by simpa using hardWall_add_one hR (hardWall_zero hR)⟩
  have h1_wall : HardWall rows 1 := by simpa using hardWall_add_one hR (hardWall_zero hR)
  obtain ⟨g0, hg0_cov, hg0_max⟩ := hval.1
  let n := size c
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hval0 : RnCarlson313.value c = 0 := by
      obtain ⟨i, hi⟩ := hg0_max.1
      exact absurd i.isLt (by omega)
    rw [hHc] at hval0
    have hδ0 : 0 < δ := by
      rw [← add_lt_add_iff_left base, add_zero, hbd_eq]; exact hbd
    exact (hδ0.trans_le hδH).ne' hval0
  let P : Fin n → Fin n → Prop := fun i j => rel c 1 i.val j.val
  let Q : Fin n → Fin n → Prop := fun i j => rel c 2 i.val j.val
  have h2w : Alexander313.Wilken.PureRelations.R2 Lw d := by
    rwa [(RnWilken313.agree hR).2] at h2
  have hcof : ∀ w < Lw, ∃ Y : Finset Ord, (∀ y ∈ Y, w < y ∧ y < Lw) ∧
      ∃ hcard : (∅ ∪ Y).card = n,
        ∀ i j : Fin n,
          (P i j → Alexander313.Wilken.PureRelations.R1
            ((∅ ∪ Y).orderEmbOfFin hcard i) ((∅ ∪ Y).orderEmbOfFin hcard j)) ∧
          (Q i j → Alexander313.Wilken.PureRelations.R2
            ((∅ ∪ Y).orderEmbOfFin hcard i) ((∅ ∪ Y).orderEmbOfFin hcard j)) := by
    intro w hw
    obtain ⟨m, hm⟩ := exists_T_gt_of_lt_omega_pow_omega hw
    let f : Fin n → Ord := fun i => T m + (1 + g0 i)
    have hf_mono : StrictMono f := fun i j hij =>
      (add_lt_add_iff_left _).2 ((add_lt_add_iff_left 1).2 (hg0_cov.1 hij))
    let Y := Finset.univ.image f
    refine ⟨Y, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.1 hy with ⟨i, -, rfl⟩
      have h1g_pos : (0 : Ord) < 1 + g0 i := zero_lt_one.trans_le le_self_add
      have hgi_lt : g0 i < coreBound := (hg0_max.2 ⟨i, rfl⟩).trans_lt hH_lt_core
      have h1g_lt : 1 + g0 i < coreBound := add_lt_coreBound_of_hardWall h1_mem hgi_lt
      refine ⟨hm.trans (lt_add_pos _ h1g_pos), ?_⟩
      have hstep : T m + (1 + g0 i) < T m * ((2 : ℕ) : Ord) := by
        rw [show ((2 : ℕ) : Ord) = 1 + 1 by norm_num, mul_add_one, mul_one]
        exact (add_lt_add_iff_left _).2 (h1g_lt.trans_le (coreBound_le_T m))
      have h2w' : T m * ((2 : ℕ) : Ord) < L (m + 1) := by
        rw [← T_mul_omega_eq_L_succ m]
        exact mul_nat_lt_mul_omega (T_pos m) 2
      exact (hstep.trans h2w').trans (L_lt_mul_omega_pow_omega (m + 1))
    · have hcard : (∅ ∪ Y).card = n := by
        simp [Y, Finset.card_image_of_injective _ hf_mono.injective]
      refine ⟨hcard, fun i j => ?_⟩
      have hev : ∀ t : Fin n, (∅ ∪ Y).orderEmbOfFin hcard t = f t := fun t => by
        have := Finset.orderEmbOfFin_unique hcard (f := f)
          (fun s => by simp [Y]) hf_mono
        exact (congrArg (fun e => e t) this).symm
      rw [hev i, hev j, ← (RnWilken313.agree hR).1, ← (RnWilken313.agree hR).2]
      constructor
      · intro hP
        have hr := hg0_cov.2 1 (by decide) i j hP
        have hle := rows_le hR (by decide) hr
        have h1pos : (0 : Ord) < 1 + g0 i := zero_lt_one.trans_le le_self_add
        have h1le : 1 + g0 i ≤ 1 + g0 j := (add_le_add_iff_left 1).2 hle
        rw [(T_shift hR m h1pos h1le).1, shift_row hR h1_wall (Or.inl rfl) hle]
        exact hr
      · intro hQ
        have hr := hg0_cov.2 2 le_rfl i j hQ
        have hle := rows_le hR (by decide) hr
        have h1pos : (0 : Ord) < 1 + g0 i := zero_lt_one.trans_le le_self_add
        have h1le : 1 + g0 i ≤ 1 + g0 j := (add_le_add_iff_left 1).2 hle
        rw [(T_shift hR m h1pos h1le).2, shift_row hR h1_wall (Or.inr rfl) hle]
        exact hr
  obtain ⟨Y, hY, hcard, hrel⟩ :=
    RnSignedCovering313.cofinal h2w ∅ (fun _ h => absurd h (by simp))
      n P Q hcof base hbd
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
      have hgi0 : 0 < g1 i := by
        rw [← add_lt_add_iff_left base, add_zero, hei]; exact hbi
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · rw [hR.1]
        have hr0 := hg0_cov.2 0 (by decide) i j hrel_c
        rw [hR.1] at hr0
        have hij_le : i ≤ j := by
          by_contra hlt
          exact (hg0_cov.1 (not_le.1 hlt)).not_ge hr0
        rcases hij_le.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (RnAnFamily.sub_lt_sub_of_le hbi.le (emb.strictMono hlt)).le
      · have hr := (hrel i j).1 hrel_c
        rw [← (RnWilken313.agree hR).1] at hr
        have hle : g1 i ≤ g1 j := by
          rw [← add_le_add_iff_left base, hei, hej]; exact rows_le hR (by decide) hr
        have hsh := shift_of_const_on hR hgi0 hle fun u hu p q hp hp' hq hq' =>
          hC u hu p q hp (hp'.trans_lt (hej.symm ▸ hdj)) hq (hq'.trans_lt (hej.symm ▸ hdj))
        rw [hei, hej] at hsh
        exact hsh.1.1 hr
      · have hr := (hrel i j).2 hrel_c
        rw [← (RnWilken313.agree hR).2] at hr
        have hle : g1 i ≤ g1 j := by
          rw [← add_le_add_iff_left base, hei, hej]; exact rows_le hR le_rfl hr
        have hsh := shift_of_const_on hR hgi0 hle fun u hu p q hp hp' hq hq' =>
          hC u hu p q hp (hp'.trans_lt (hej.symm ▸ hdj)) hq (hq'.trans_lt (hej.symm ▸ hdj))
        rw [hei, hej] at hsh
        exact hsh.2.1 hr
  let imax : Fin n := ⟨n - 1, by omega⟩
  have hmax_g1 : IsGreatest (Set.range g1) (g1 imax) := by
    refine ⟨⟨imax, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hg1_cov.1.monotone (Fin.mk_le_mk.2 (by omega))
  have hle_val : RnCarlson313.value c ≤ g1 imax := hval.2 ⟨g1, hg1_cov, hmax_g1⟩
  have hlt_δ : g1 imax < δ :=
    sub_lt_of_lt_add' (hY _ (hemb_mem imax)).1.le
      (by rw [hbd_eq]; exact (hY _ (hemb_mem imax)).2)
  rw [hHc] at hle_val
  exact (hδH.trans hle_val).not_gt hlt_δ

/-! ### 2. Inductive structure of the `ω`-branch `<₂`-fork above `Lw` -/

private structure OmegaInner (rows : Rows) (k : ℕ) : Prop where
  targets_le : ∀ {y}, Lw < y → y ≤ B k →
    (rows 2 Lw y ↔ ∃ i : Fin k, y = B (i.val + 1))
  no_rowOne_ep : ∀ (i : Fin k) {y}, B (i.val + 1) < y → ¬ rows 1 (B (i.val + 1)) y
  blk_shift : ∀ (j : Fin k) {a b}, 0 < a → a ≤ b → b < coreBound →
    (rows 1 (B j.val + a) (B j.val + b) ↔ rows 1 a b) ∧
    (rows 2 (B j.val + a) (B j.val + b) ↔ rows 2 a b)
  uniq_pred : ∀ (i : Fin k) {u}, u < B (i.val + 1) →
    (rows 2 u (B (i.val + 1)) ↔ u = Lw)

private theorem OmegaInner.no_rowOne_above (hR : presents (· ≤ 2) false rows) {k : ℕ}
    (hI : OmegaInner rows k) {u z : Ord} (hLu : Lw < u) (huB : u ≤ B k) (hBz : B k < z) :
    ¬ rows 1 u z := by
  rcases decompose_blocks k hLu huB with ⟨j, rfl⟩ | ⟨j, a, ha0, hac, rfl⟩
  · have hj_le : B (j.val + 1) ≤ B k := B_strictMono.monotone j.isLt
    exact hI.no_rowOne_ep j (hj_le.trans_lt hBz)
  · have hj_top : B j.val + coreBound ≤ B k := by
      rw [← B_succ]; exact B_strictMono.monotone j.isLt
    exact block_no_rowOne_above hR (fun hp hpq hq => (hI.blk_shift j hp hpq hq).1)
      ha0 hac (hj_top.trans hBz.le)

private theorem omegaInner_zero : OmegaInner rows 0 where
  targets_le := fun {y} hLy hy0 => by rw [B_zero] at hy0; exact absurd (hLy.trans_le hy0) (lt_irrefl _)
  no_rowOne_ep := fun i => i.elim0
  blk_shift := fun j => j.elim0
  uniq_pred := fun i => i.elim0

private theorem omegaInner_step (hR : presents (· ≤ 2) false rows) {k : ℕ}
    (hI : OmegaInner rows k) : OmegaInner rows (k + 1) := by
  let base : Ord := B k
  let top : Ord := B (k + 1)
  have htop_eq : top = base + coreBound := B_succ k
  have hbase_ge : Lw ≤ base := Lw_le_B k
  -- (a) No `<₂`-target of `Lw` strictly inside `(base, top)`
  have hnoShort : ∀ y, base < y → y < top → ¬ rows 2 Lw y := by
    intro y hby hyt h2y
    let D : Set Ord := {d | base < d ∧ rows 2 Lw d}
    have hDne : D.Nonempty := ⟨y, hby, h2y⟩
    let d := sInf D
    have hd : base < d ∧ rows 2 Lw d := csInf_mem hDne
    have hdt : d < base + coreBound := by
      rw [← htop_eq]; exact (csInf_le' (s := D) ⟨hby, h2y⟩).trans_lt hyt
    have hC : ∀ u ≤ base, ∀ p q, base < p → p < d → base < q → q < d →
        (rows 1 u p ↔ rows 1 u q) ∧ (rows 2 u p ↔ rows 2 u q) := by
      intro u hu p q hbp hpd hbq hqd
      rcases lt_trichotomy u Lw with huL | rfl | hLu
      · exact ⟨Lw_const_lt hR huL (hbase_ge.trans hbp.le) (hbase_ge.trans hbq.le),
          iff_of_false (Lw_no_rowTwo_crossing hR huL (hbase_ge.trans hbp.le))
            (Lw_no_rowTwo_crossing hR huL (hbase_ge.trans hbq.le))⟩
      · exact ⟨iff_of_true (Lw_rowOne_all hR (hbase_ge.trans hbp.le))
            (Lw_rowOne_all hR (hbase_ge.trans hbq.le)),
          iff_of_false (fun r => hpd.not_ge (csInf_le' (s := D) ⟨hbp, r⟩))
            (fun r => hqd.not_ge (csInf_le' (s := D) ⟨hbq, r⟩))⟩
      · have np := hI.no_rowOne_above hR hLu hu hbp
        have nq := hI.no_rowOne_above hR hLu hu hbq
        exact ⟨iff_of_false np nq,
          iff_of_false (fun r => np (rows2_rows1 hR r)) (fun r => nq (rows2_rows1 hR r))⟩
    exact noShort_above_Lw hR hd.1 hdt hC hd.2
  -- (b) Constancy on `(base, top)` from `≤ base`, hence block shift on `(base, top)`
  have hC_top : ∀ u ≤ base, ∀ p q, base < p → p < top → base < q → q < top →
      (rows 1 u p ↔ rows 1 u q) ∧ (rows 2 u p ↔ rows 2 u q) := by
    intro u hu p q hbp hpt hbq hqt
    rcases lt_trichotomy u Lw with huL | rfl | hLu
    · exact ⟨Lw_const_lt hR huL (hbase_ge.trans hbp.le) (hbase_ge.trans hbq.le),
        iff_of_false (Lw_no_rowTwo_crossing hR huL (hbase_ge.trans hbp.le))
          (Lw_no_rowTwo_crossing hR huL (hbase_ge.trans hbq.le))⟩
    · exact ⟨iff_of_true (Lw_rowOne_all hR (hbase_ge.trans hbp.le))
          (Lw_rowOne_all hR (hbase_ge.trans hbq.le)),
        iff_of_false (hnoShort p hbp hpt) (hnoShort q hbq hqt)⟩
    · have np := hI.no_rowOne_above hR hLu hu hbp
      have nq := hI.no_rowOne_above hR hLu hu hbq
      exact ⟨iff_of_false np nq,
        iff_of_false (fun r => np (rows2_rows1 hR r)) (fun r => nq (rows2_rows1 hR r))⟩
  have hblk_k : ∀ {a b}, 0 < a → a ≤ b → b < coreBound →
      (rows 1 (base + a) (base + b) ↔ rows 1 a b) ∧ (rows 2 (base + a) (base + b) ↔ rows 2 a b) :=
    fun ha hab hb => shift_of_const_on hR ha hab fun u hu p q hp hp' hq hq' =>
      hC_top u hu p q hp (hp'.trans_lt (by rw [htop_eq]; exact (add_lt_add_iff_left base).2 hb))
        hq (hq'.trans_lt (by rw [htop_eq]; exact (add_lt_add_iff_left base).2 hb))
  -- (c) Prefix isomorphism `[Lw, top) ≃ [L k, T k + coreBound)`
  have hiso : ∀ {α β : Ord}, α < β → β < coreBound * ((k + 1 : ℕ) : Ord) →
      (rows 1 (Lw + α) (Lw + β) ↔ rows 1 (L k + α) (L k + β)) ∧
      (rows 2 (Lw + α) (Lw + β) ↔ rows 2 (L k + α) (L k + β)) := by
    intro α β hαβ hβtop
    rcases eq_zero_or_pos α with rfl | hα0
    · simp only [add_zero]
      have h1 : rows 1 Lw (Lw + β) ↔ rows 1 (L k) (L k + β) :=
        iff_of_true (Lw_rowOne_all hR le_self_add) (L_rowOne_all hR k le_self_add)
      refine ⟨h1, ?_⟩
      rcases le_or_gt β (coreBound * (k : Ord)) with hβk | hkβ
      · rw [hI.targets_le (lt_add_pos _ hαβ) ((add_le_add_iff_left _).2 hβk)]
        have hLk2 := L_rowTwo_targets_iff hR k (lt_add_pos (L k) hαβ)
        change rows 2 (L k) (L k + β) ↔ _ at hLk2
        rw [hLk2]
        constructor
        · rintro ⟨i, hi⟩
          refine ⟨i, ?_⟩
          have hβeq : β = coreBound * ((i.val + 1 : ℕ) : Ord) := add_left_cancel hi
          rw [L, hβeq, mul_add]
        · rintro ⟨i, hi⟩
          refine ⟨i, ?_⟩
          have hβeq : β = coreBound * ((i.val + 1 : ℕ) : Ord) := by
            rw [L, mul_add] at hi
            exact add_left_cancel hi
          rw [B, hβeq]
      · have hno1 : ¬ rows 2 Lw (Lw + β) :=
          hnoShort _ ((add_lt_add_iff_left Lw).2 hkβ) (by rwa [show top = Lw + coreBound * ((k + 1 : ℕ) : Ord) from rfl, add_lt_add_iff_left])
        have hno2 : ¬ rows 2 (L k) (L k + β) := by
          have hTlt : T k < L k + β := by rw [T_eq_L_add]; exact (add_lt_add_iff_left _).2 hkβ
          exact (T_shiftWall hR k (L k) (by rw [T_eq_L_add]; exact le_self_add)).2 _ hTlt
        exact iff_of_false hno1 hno2
    · rcases le_or_gt α (coreBound * (k : Ord)) with hαk | hkα
      · have hαk' : α ≤ 0 + coreBound * (k : Ord) := by simpa using hαk
        rcases decompose_blocks (base := 0) k hα0 hαk' with ⟨j, rfl⟩ | ⟨j, a, ha0, hac, rfl⟩
        · simp only [zero_add] at hαβ ⊢
          have n1 : ¬ rows 1 (B (j.val + 1)) (Lw + β) :=
            hI.no_rowOne_ep j ((add_lt_add_iff_left Lw).2 hαβ)
          have n2 : ¬ rows 1 (L k + coreBound * ((j.val + 1 : ℕ) : Ord)) (L k + β) := by
            have heq : L k + coreBound * ((j.val + 1 : ℕ) : Ord) =
                coreBound * (ω ^ (k : Ord) + ((j.val + 1 : ℕ) : Ord)) := by
              rw [mul_add]; rfl
            rw [heq]
            exact L_target_not_rowOne hR k j (by rw [← heq]; exact (add_lt_add_iff_left _).2 hαβ)
          exact ⟨iff_of_false n1 n2,
            iff_of_false (fun r => n1 (rows2_rows1 hR r)) (fun r => n2 (rows2_rows1 hR r))⟩
        · simp only [zero_add] at hαβ ⊢
          rcases lt_or_ge β (coreBound * ((j.val + 1 : ℕ) : Ord)) with hβj | hjβ
          · have hβ_gt : coreBound * (j.val : Ord) < β := (lt_add_pos _ ha0).trans hαβ
            let b := β - coreBound * (j.val : Ord)
            have hβ_eq : coreBound * (j.val : Ord) + b = β := Ordinal.add_sub_cancel_of_le hβ_gt.le
            have hab : a < b := by
              rw [← add_lt_add_iff_left (coreBound * (j.val : Ord)), hβ_eq]; exact hαβ
            have hbc : b < coreBound := by
              rw [← add_lt_add_iff_left (coreBound * (j.val : Ord)), hβ_eq, ← mul_add_one,
                ← Nat.cast_succ]
              exact hβj
            rw [← hβ_eq, ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc]
            have s1 := hI.blk_shift j ha0 hab.le hbc
            have s2 := L_block_shift hR k j ha0 hab.le hbc
            exact ⟨s1.1.trans s2.1.symm, s1.2.trans s2.2.symm⟩
          · have hj_eq : coreBound * (j.val : Ord) + coreBound =
                coreBound * ((j.val + 1 : ℕ) : Ord) := by rw [Nat.cast_succ, mul_add_one]
            have n1 : ¬ rows 1 (Lw + (coreBound * (j.val : Ord) + a)) (Lw + β) := by
              rw [← add_assoc]
              exact block_no_rowOne_above hR (fun hp hpq hq => (hI.blk_shift j hp hpq hq).1)
                ha0 hac (by rw [add_assoc, hj_eq]; exact (add_le_add_iff_left _).2 hjβ)
            have n2 : ¬ rows 1 (L k + (coreBound * (j.val : Ord) + a)) (L k + β) := by
              rw [← add_assoc]
              exact block_no_rowOne_above hR (fun hp hpq hq => (L_block_shift hR k j hp hpq hq).1)
                ha0 hac (by rw [add_assoc, hj_eq]; exact (add_le_add_iff_left _).2 hjβ)
            exact ⟨iff_of_false n1 n2,
              iff_of_false (fun r => n1 (rows2_rows1 hR r)) (fun r => n2 (rows2_rows1 hR r))⟩
      · -- `coreBound * k < α < β < coreBound * (k + 1)`
        let a := α - coreBound * (k : Ord)
        let b := β - coreBound * (k : Ord)
        have hα_eq : coreBound * (k : Ord) + a = α := Ordinal.add_sub_cancel_of_le hkα.le
        have hβ_eq : coreBound * (k : Ord) + b = β := Ordinal.add_sub_cancel_of_le (hkα.trans hαβ).le
        have ha0 : 0 < a := by
          rw [← add_lt_add_iff_left (coreBound * (k : Ord)), add_zero, hα_eq]; exact hkα
        have hab : a < b := by
          rw [← add_lt_add_iff_left (coreBound * (k : Ord)), hα_eq, hβ_eq]; exact hαβ
        have hbc : b < coreBound := by
          rw [← add_lt_add_iff_left (coreBound * (k : Ord)), hβ_eq, ← mul_add_one, ← Nat.cast_succ]
          exact hβtop
        rw [← hα_eq, ← hβ_eq, ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc]
        have s1 := hblk_k ha0 hab.le hbc
        have s2 := T_shift hR k ha0 hab.le
        rw [T_eq_L_add] at s2
        exact ⟨s1.1.trans s2.1.symm, s1.2.trans s2.2.symm⟩
  -- (d) Prove `rows 2 Lw top` via `R2_of_finiteExtensionReflection`
  have h2top : rows 2 Lw top := by
    rw [(RnWilken313.agree hR).2]
    refine R2_of_finiteExtensionReflection Lw top (Lw_le_B (k + 1)) fun F hF => ?_
    obtain ⟨n, hn⟩ := finset_lt_T (F.filter (· < Lw)) (fun x hx => (Finset.mem_filter.1 hx).2)
    let W : Ord := T n
    have hW : ShiftWall rows W := T_shiftWall hR n
    let fold : Ord → Ord := fun x => if x < Lw then x else W + (L k + (x - Lw))
    have hW_top_lt : W + (T k + coreBound) < Lw := by
      let m := max n k
      have h1 : T n ≤ T m := T_strictMono.monotone (le_max_left n k)
      have h2 : T k ≤ T m := T_strictMono.monotone (le_max_right n k)
      have h3 : coreBound ≤ T m := coreBound_le_T m
      have hsum : T n + (T k + coreBound) ≤ T m * ((3 : ℕ) : Ord) := by
        rw [show ((3 : ℕ) : Ord) = 1 + (1 + 1) by norm_num, mul_add, mul_add, mul_one]
        exact add_le_add h1 (add_le_add h2 h3)
      have hlt : T m * ((3 : ℕ) : Ord) < L (m + 1) := by
        rw [← T_mul_omega_eq_L_succ m]
        exact mul_nat_lt_mul_omega (T_pos m) 3
      exact (hsum.trans_lt hlt).trans (L_lt_mul_omega_pow_omega (m + 1))
    have hfold_lt : ∀ x ∈ F, fold x < Lw := fun x hx => by
      dsimp only [fold]
      split_ifs with hxL
      · exact hxL
      · have hLx : Lw ≤ x := not_lt.1 hxL
        have hsub : x - Lw < coreBound * ((k + 1 : ℕ) : Ord) := sub_lt_of_lt_add' hLx (hF x hx)
        have hLk_lt : L k + (x - Lw) < T k + coreBound := by
          rw [T_eq_L_add k, add_assoc, ← mul_add_one, ← Nat.cast_succ]
          exact (add_lt_add_iff_left (L k)).2 hsub
        exact ((add_lt_add_iff_left W).2 hLk_lt).trans hW_top_lt
    have hfold_pres : PreservesPattern F fold := by
      refine preservesPattern_of_lt hR fun x hx y hy hxy => ?_
      rcases lt_or_ge x Lw with hxL | hLx
      · have hxW : x < W := hn x (Finset.mem_filter.2 ⟨hx, hxL⟩)
        rcases lt_or_ge y Lw with hyL | hLy
        · simp only [fold, if_pos hxL, if_pos hyL]
          exact ⟨hxy, trivial, trivial⟩
        · simp only [fold, if_pos hxL, if_neg (not_lt.2 hLy)]
          have hWlt : W < W + (L k + (y - Lw)) :=
            lt_add_pos W ((L_pos k).trans_le le_self_add)
          have hWlt_y : W < y := (T_lt_mul_omega_pow_omega n).trans_le hLy
          refine ⟨hxW.trans hWlt,
            (hW x hxW.le).1 _ _ hWlt hWlt_y,
            iff_of_false ((hW x hxW.le).2 _ hWlt) ((hW x hxW.le).2 _ hWlt_y)⟩
      · have hLy : Lw ≤ y := hLx.trans hxy.le
        simp only [fold, if_neg (not_lt.2 hLx), if_neg (not_lt.2 hLy)]
        let α := x - Lw
        let β := y - Lw
        have hx_eq : Lw + α = x := Ordinal.add_sub_cancel_of_le hLx
        have hy_eq : Lw + β = y := Ordinal.add_sub_cancel_of_le hLy
        have hαβ : α < β := by rw [← add_lt_add_iff_left Lw, hx_eq, hy_eq]; exact hxy
        have hβtop : β < coreBound * ((k + 1 : ℕ) : Ord) := sub_lt_of_lt_add' hLy (hF y hy)
        have hLkα_pos : 0 < L k + α := (L_pos k).trans_le le_self_add
        have hLk_lt : L k + α < L k + β := (add_lt_add_iff_left (L k)).2 hαβ
        have hsh := hW.shift hR hLkα_pos hLk_lt.le
        have hiso' := hiso hαβ hβtop
        rw [hx_eq, hy_eq] at hiso'
        exact ⟨(add_lt_add_iff_left W).2 hLk_lt,
          hsh.1.trans hiso'.1.symm, hsh.2.trans hiso'.2.symm⟩
    refine ⟨fold, hfold_lt, fun x _ h => if_pos h, hfold_pres, ?_⟩
    -- Unfold any `G ⊆ (< Lw)` containing `fold(F)` back into `(< top)`
    intro G hG hinc
    let WT : Ord := W + T k
    have hWT_wall : ShiftWall rows WT := hW.add hR (T_shiftWall hR k)
    let D : Finset Ord := insert 0 ((G.filter (WT ≤ ·)).image (fun x => x - WT))
    have hD0 : (0 : Ord) ∈ D := Finset.mem_insert_self _ _
    have hDm : ∀ x ∈ G, WT ≤ x → x - WT ∈ D := fun x hx hWTx =>
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, hWTx⟩))
    have hD_lt : ∀ d ∈ D, d < Lw := by
      intro d hd
      rcases Finset.mem_insert.1 hd with rfl | hd'
      · exact Lw_pos
      · rcases Finset.mem_image.1 hd' with ⟨x, hx, rfl⟩
        exact (Ordinal.sub_le.2 le_add_self).trans_lt (hG x (Finset.mem_filter.1 hx).1)
    have hcL : coreBound ≤ Lw := (coreBound_le_T 0).trans (T_lt_mul_omega_pow_omega 0).le
    have hr1 : rows 1 coreBound Lw := coreBound_rowOne_all hR hcL
    rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection] at hr1
    obtain ⟨p, hp_lt, hp_fix, hp_pres⟩ := hr1.2 D hD_lt
    have hp0 : p 0 = 0 := hp_fix 0 hD0 coreBound_pos
    let unf : Ord → Ord := fun x =>
      if x < W + L k then x
      else if x ≤ WT then Lw + (x - (W + L k))
      else base + p (x - WT)
    have hunf_lt : ∀ x ∈ G, unf x < top := fun x hx => by
      dsimp only [unf]
      split_ifs with h1 h2
      · exact (hG x hx).trans (hbase_ge.trans_lt (by rw [htop_eq]; exact lt_add_pos base coreBound_pos))
      · have hsub : x - (W + L k) ≤ coreBound * (k : Ord) := by
          rw [← add_le_add_iff_left (W + L k), Ordinal.add_sub_cancel_of_le (not_lt.1 h1),
            add_assoc, ← T_eq_L_add k]
          exact h2
        exact ((add_le_add_iff_left Lw).2 hsub).trans_lt
          (by rw [htop_eq]; exact lt_add_pos base coreBound_pos)
      · rw [htop_eq]
        exact (add_lt_add_iff_left base).2 (hp_lt _ (hDm x hx (not_le.1 h2).le))
    have hunf_fix : ∀ x ∈ F, unf (fold x) = x := fun x hx => by
      by_cases hxL : x < Lw
      · have hxW : x < W := hn x (Finset.mem_filter.2 ⟨hx, hxL⟩)
        have hxWL : x < W + L k := hxW.trans (lt_add_pos W (L_pos k))
        simp only [fold, if_pos hxL, unf, if_pos hxWL]
      · have hxl : Lw ≤ x := not_lt.1 hxL
        have hfx : fold x = W + L k + (x - Lw) := by
          simp only [fold, if_neg hxL, add_assoc]
        have hfx_ge : W + L k ≤ fold x := by rw [hfx]; exact le_self_add
        dsimp only [unf]
        rw [if_neg (not_lt.2 hfx_ge)]
        by_cases hfx_le : fold x ≤ WT
        · rw [if_pos hfx_le, hfx, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel_of_le hxl]
        · rw [if_neg hfx_le]
          have hWT_lt : WT < fold x := not_le.1 hfx_le
          have hbase_lt : base < x := by
            have h1 : W + L k + coreBound * (k : Ord) = WT := by
              simp only [WT, T_eq_L_add k, add_assoc]
            rw [← h1, hfx] at hWT_lt
            have h2 := (add_lt_add_iff_left (W + L k)).1 hWT_lt
            have h3 := (add_lt_add_iff_left Lw).2 h2
            rwa [Ordinal.add_sub_cancel_of_le hxl] at h3
          have hsub_eq : fold x - WT = x - base := by
            have h1 : WT + (x - base) = fold x := by
              rw [hfx]
              calc WT + (x - base)
                  = (W + L k + coreBound * (k : Ord)) + (x - base) := by
                      simp only [WT, T_eq_L_add k, add_assoc]
                _ = W + L k + (coreBound * (k : Ord) + (x - base)) := by rw [add_assoc]
                _ = W + L k + (x - Lw) := by
                      congr 1
                      apply add_left_cancel (a := Lw)
                      rw [← add_assoc]
                      change base + (x - base) = Lw + (x - Lw)
                      rw [Ordinal.add_sub_cancel_of_le hbase_lt.le,
                        Ordinal.add_sub_cancel_of_le hxl]
            rw [← h1, Ordinal.add_sub_cancel]
          have hsub_lt : fold x - WT < coreBound := by
            rw [hsub_eq]; exact sub_lt_of_lt_add' hbase_lt.le (by rw [← htop_eq]; exact hF x hx)
          rw [hp_fix _ (hDm _ (hinc x hx) hWT_lt.le) hsub_lt, hsub_eq,
            Ordinal.add_sub_cancel_of_le hbase_lt.le]
    have hcross_R1 : ∀ {x z w : Ord}, x < W + L k → W + L k ≤ z → Lw ≤ w →
        (rows 1 x w ↔ rows 1 x z) ∧ (rows 2 x w ↔ rows 2 x z) := by
      intro x z w hx hz hw
      have hWL_lt_w : W + L k < w :=
        ((add_lt_add_iff_left W).2
          (by rw [T_eq_L_add k]; exact le_self_add.trans_lt (lt_add_pos _ coreBound_pos))).trans
          (hW_top_lt.trans_le hw)
      rcases le_or_gt x W with hxW | hWx_lt
      · have hWz : W < z := (lt_add_pos W (L_pos k)).trans_le hz
        have hWw : W < w := (lt_add_pos W (L_pos k)).trans hWL_lt_w
        exact ⟨(hW x hxW).1 w z hWw hWz,
          iff_of_false ((hW x hxW).2 w hWw) ((hW x hxW).2 z hWz)⟩
      · let a := x - W
        have hWa : W + a = x := Ordinal.add_sub_cancel_of_le hWx_lt.le
        have ha0 : 0 < a := by rw [← add_lt_add_iff_left W, add_zero, hWa]; exact hWx_lt
        have haL : a < L k := by rw [← add_lt_add_iff_left W, hWa]; exact hx
        have hW_le_z : W ≤ z := le_self_add.trans hz
        have hW_le_w : W ≤ w := le_self_add.trans hWL_lt_w.le
        let z' := z - W
        let w' := w - W
        have hz' : W + z' = z := Ordinal.add_sub_cancel_of_le hW_le_z
        have hw' : W + w' = w := Ordinal.add_sub_cancel_of_le hW_le_w
        have hLz' : L k ≤ z' := by rw [← add_le_add_iff_left W, hz']; exact hz
        have hLw' : L k ≤ w' := by rw [← add_le_add_iff_left W, hw']; exact hWL_lt_w.le
        have shw := hW.shift hR ha0 (haL.le.trans hLw')
        have shz := hW.shift hR ha0 (haL.le.trans hLz')
        rw [hWa, hw'] at shw
        rw [hWa, hz'] at shz
        have hcb := L_below_const_and_no_rowTwo hR k haL
        exact ⟨(shw.1.trans (hcb.1 w' z' hLw' hLz')).trans shz.1.symm,
          iff_of_false (fun r => hcb.2 w' hLw' (shw.2.1 r))
            (fun r => hcb.2 z' hLz' (shz.2.1 r))⟩
    have hunf_ge_L : ∀ {y : Ord}, y ∈ G → W + L k ≤ y → Lw ≤ unf y := by
      intro y _ hyl
      dsimp only [unf]
      rw [if_neg (not_lt.2 hyl)]
      split_ifs
      · exact le_self_add
      · exact hbase_ge.trans le_self_add
    have hunf_pres : PreservesPattern G unf := by
      apply preservesPattern_of_lt hR
      intro x hx y hy hxy
      by_cases hx1 : x < W + L k
      · by_cases hy1 : y < W + L k
        · simp only [unf, if_pos hx1, if_pos hy1]
          exact ⟨hxy, trivial, trivial⟩
        · have hyl : W + L k ≤ y := not_lt.1 hy1
          have hge := hunf_ge_L hy hyl
          have hlt' : x < unf y := (hG x hx).trans_le hge
          have hcr := hcross_R1 hx1 hyl hge
          simp only [unf, if_pos hx1]
          exact ⟨hlt', hcr.1, hcr.2⟩
      · have hxl : W + L k ≤ x := not_lt.1 hx1
        have hyl : W + L k ≤ y := hxl.trans hxy.le
        have hy1 : ¬ y < W + L k := not_lt.2 hyl
        by_cases hx2 : x ≤ WT
        · by_cases hy2 : y ≤ WT
          · -- R2, R2
            simp only [unf, if_neg hx1, if_neg hy1, if_pos hx2, if_pos hy2]
            have hαβ : x - (W + L k) < y - (W + L k) := RnAnFamily.sub_lt_sub_of_le hxl hxy
            have hβk : y - (W + L k) ≤ coreBound * (k : Ord) := by
              rw [← add_le_add_iff_left (W + L k), Ordinal.add_sub_cancel_of_le hyl,
                add_assoc, ← T_eq_L_add k]
              exact hy2
            have hβtop : y - (W + L k) < coreBound * ((k + 1 : ℕ) : Ord) :=
              hβk.trans_lt (mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self k) coreBound_pos)
            have hiso' := hiso hαβ hβtop
            have hsh := hW.shift hR ((L_pos k).trans_le le_self_add)
              ((add_le_add_iff_left (L k)).2 hαβ.le)
            rw [← add_assoc, ← add_assoc, Ordinal.add_sub_cancel_of_le hxl,
              Ordinal.add_sub_cancel_of_le hyl] at hsh
            exact ⟨(add_lt_add_iff_left _).2 hαβ, hiso'.1.trans hsh.1.symm, hiso'.2.trans hsh.2.symm⟩
          · -- R2, R3
            have hWTy : WT < y := not_le.1 hy2
            have hdy_pos : 0 < y - WT := by
              rw [← add_lt_add_iff_left WT, add_zero, Ordinal.add_sub_cancel_of_le hWTy.le]; exact hWTy
            have hp_pos : 0 < p (y - WT) := by
              rw [← hp0]; exact (hp_pres.2.1 _ hD0 _ (hDm y hy hWTy.le)).2 hdy_pos
            have hp_lt' : p (y - WT) < coreBound := hp_lt _ (hDm y hy hWTy.le)
            have hux_le_base : Lw + (x - (W + L k)) ≤ base := by
              have hsub : x - (W + L k) ≤ coreBound * (k : Ord) := by
                rw [← add_le_add_iff_left (W + L k), Ordinal.add_sub_cancel_of_le hxl,
                  add_assoc, ← T_eq_L_add k]
                exact hx2
              exact (add_le_add_iff_left Lw).2 hsub
            simp only [unf, if_neg hx1, if_neg hy1, if_pos hx2, if_neg hy2]
            refine ⟨hux_le_base.trans_lt (lt_add_pos base hp_pos), ?_, ?_⟩
            · rcases hxl.eq_or_lt with rfl | hWLx
              · simp only [Ordinal.sub_self, add_zero]
                have hr_src : rows 1 (W + L k) y := by
                  have h1 : rows 1 (L k) (y - W) :=
                    L_rowOne_all hR k (by
                      rw [← add_le_add_iff_left W, Ordinal.add_sub_cancel_of_le (le_self_add.trans hyl)]
                      exact hyl)
                  have hsh := hW.shift hR (L_pos k) (by
                    rw [← add_le_add_iff_left W, Ordinal.add_sub_cancel_of_le (le_self_add.trans hyl)]
                    exact hyl)
                  rw [Ordinal.add_sub_cancel_of_le (le_self_add.trans hyl)] at hsh
                  exact hsh.1.2 h1
                exact iff_of_true (Lw_rowOne_all hR (hbase_ge.trans le_self_add)) hr_src
              · have hL_ux : Lw < Lw + (x - (W + L k)) :=
                  lt_add_pos Lw (by
                    rw [← add_lt_add_iff_left (W + L k), add_zero, Ordinal.add_sub_cancel_of_le hWLx.le]
                    exact hWLx)
                have n1 : ¬ rows 1 (Lw + (x - (W + L k))) (base + p (y - WT)) :=
                  hI.no_rowOne_above hR hL_ux hux_le_base (lt_add_pos base hp_pos)
                have n2 : ¬ rows 1 x y := by
                  have hWx : W < x := (lt_add_pos W (L_pos k)).trans hWLx
                  have hLx' : L k < x - W := by
                    rw [← add_lt_add_iff_left W, Ordinal.add_sub_cancel_of_le hWx.le]; exact hWLx
                  have hx'T : x - W ≤ T k := by
                    rw [← add_le_add_iff_left W, Ordinal.add_sub_cancel_of_le hWx.le]; exact hx2
                  have hTy' : T k < y - W := by
                    rw [← add_lt_add_iff_left W, Ordinal.add_sub_cancel_of_le (hWx.le.trans hxy.le)]
                    exact hWTy
                  have hsh := hW.shift hR ((L_pos k).trans hLx') (hx'T.trans hTy'.le)
                  rw [Ordinal.add_sub_cancel_of_le hWx.le,
                    Ordinal.add_sub_cancel_of_le (hWx.le.trans hxy.le)] at hsh
                  exact fun r => L_no_rowOne_above_T hR k hLx' hx'T hTy' (hsh.1.1 r)
                exact iff_of_false n1 n2
            · have n_src : ¬ rows 2 x y := (hWT_wall x hx2).2 y hWTy
              have n_tgt : ¬ rows 2 (Lw + (x - (W + L k))) (base + p (y - WT)) := by
                rcases hxl.eq_or_lt with rfl | hWLx
                · simp only [Ordinal.sub_self, add_zero]
                  exact hnoShort _ (lt_add_pos base hp_pos)
                    (by rw [htop_eq]; exact (add_lt_add_iff_left base).2 hp_lt')
                · have hL_ux : Lw < Lw + (x - (W + L k)) :=
                    lt_add_pos Lw (by
                      rw [← add_lt_add_iff_left (W + L k), add_zero, Ordinal.add_sub_cancel_of_le hWLx.le]
                      exact hWLx)
                  exact fun r => hI.no_rowOne_above hR hL_ux hux_le_base
                    (lt_add_pos base hp_pos) (rows2_rows1 hR r)
              exact iff_of_false n_tgt n_src
        · -- R3, R3
          have hWTx : WT < x := not_le.1 hx2
          have hWTy : WT < y := hWTx.trans hxy
          have hy2 : ¬ y ≤ WT := not_le.2 hWTy
          simp only [unf, if_neg hx1, if_neg hy1, if_neg hx2, if_neg hy2]
          have hdx_pos : 0 < x - WT := by
            rw [← add_lt_add_iff_left WT, add_zero, Ordinal.add_sub_cancel_of_le hWTx.le]; exact hWTx
          have hdx_lt_dy : x - WT < y - WT := RnAnFamily.sub_lt_sub_of_le hWTx.le hxy
          have hpx_pos : 0 < p (x - WT) := by
            rw [← hp0]; exact (hp_pres.2.1 _ hD0 _ (hDm x hx hWTx.le)).2 hdx_pos
          have hpx_lt_py : p (x - WT) < p (y - WT) :=
            (hp_pres.2.1 _ (hDm x hx hWTx.le) _ (hDm y hy hWTy.le)).2 hdx_lt_dy
          have hpy_lt : p (y - WT) < coreBound := hp_lt _ (hDm y hy hWTy.le)
          have hsh1 := hblk_k hpx_pos hpx_lt_py.le hpy_lt
          have hsh2 := hWT_wall.shift hR hdx_pos hdx_lt_dy.le
          rw [Ordinal.add_sub_cancel_of_le hWTx.le, Ordinal.add_sub_cancel_of_le hWTy.le] at hsh2
          have hp1 : rows 1 (p (x - WT)) (p (y - WT)) ↔ rows 1 (x - WT) (y - WT) := by
            rw [(RnWilken313.agree hR).1]
            exact hp_pres.2.2.1 _ (hDm x hx hWTx.le) _ (hDm y hy hWTy.le)
          have hp2 : rows 2 (p (x - WT)) (p (y - WT)) ↔ rows 2 (x - WT) (y - WT) := by
            rw [(RnWilken313.agree hR).2]
            exact hp_pres.2.2.2 _ (hDm x hx hWTx.le) _ (hDm y hy hWTy.le)
          exact ⟨(add_lt_add_iff_left base).2 hpx_lt_py,
            (hsh1.1.trans hp1).trans hsh2.1.symm, (hsh1.2.trans hp2).trans hsh2.2.symm⟩
    exact ⟨unf, hunf_lt, hunf_fix, hunf_pres⟩
  -- (e) `no_rowOne_ep` for `top = B (k + 1)` via `R1_iff_finiteReflection`
  have hno1_top : ∀ {y}, top < y → ¬ rows 1 top y := by
    intro y hty h1
    rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection] at h1
    let F : Finset Ord := {Lw, base, top}
    have hbase_top : base < top := by rw [htop_eq]; exact lt_add_pos base coreBound_pos
    have hLw_top : Lw < top := hbase_ge.trans_lt hbase_top
    have hF : ∀ x ∈ F, x < y := by
      intro x hx
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hLw_top.trans hty
      · exact hbase_top.trans hty
      · exact hty
    obtain ⟨f, hmaps, hfix, hpres⟩ := h1.2 F hF
    let z := f top
    have hLw_mem : Lw ∈ F := by simp [F]
    have hbase_mem : base ∈ F := by simp [F]
    have htop_mem : top ∈ F := by simp [F]
    have hz_top : z < top := hmaps top htop_mem
    have hbase_lt_z : base < z := by
      have hlt := (hpres.2.1 base hbase_mem top htop_mem).2 hbase_top
      rwa [hfix base hbase_mem hbase_top] at hlt
    have h2z : rows 2 Lw z := by
      have hr := (hpres.2.2.2 Lw hLw_mem top htop_mem).2 ((RnWilken313.agree hR).2 ▸ h2top)
      rw [hfix Lw hLw_mem hLw_top, ← (RnWilken313.agree hR).2] at hr
      exact hr
    exact hnoShort z hbase_lt_z hz_top h2z
  -- (f) `uniq_pred` for `top = B (k + 1)`
  have huniq_top : ∀ {u}, u < top → (rows 2 u top ↔ u = Lw) := by
    intro u hut
    constructor
    · intro h2u
      rcases lt_trichotomy u Lw with huL | rfl | hLu
      · exact absurd h2u (Lw_no_rowTwo_crossing hR huL (Lw_le_B (k + 1)))
      · rfl
      · rcases le_or_gt u base with huB | hBu
        · exact absurd (rows2_rows1 hR h2u)
            (hI.no_rowOne_above hR hLu huB (by rw [htop_eq]; exact lt_add_pos base coreBound_pos))
        · let a := u - base
          have hua : base + a = u := Ordinal.add_sub_cancel_of_le hBu.le
          have ha0 : 0 < a := by rw [← add_lt_add_iff_left base, add_zero, hua]; exact hBu
          have hac : a < coreBound := sub_lt_of_lt_add' hBu.le (by rwa [← htop_eq])
          rw [← hua] at h2u
          exact absurd (rows2_rows1 hR h2u)
            (block_no_rowOne_above hR (fun hp hpq hq => (hblk_k hp hpq hq).1) ha0 hac htop_eq.symm.le)
    · rintro rfl; exact h2top
  -- Assemble `OmegaInner rows (k + 1)`
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hLy hy
    rcases le_or_gt y base with hyB | hBy
    · rw [hI.targets_le hLy hyB]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩
      · rintro ⟨i, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 i.isLt with hik | hik
        · exact ⟨⟨i.val, hik⟩, hi⟩
        · have htop_le : top ≤ base := by rw [show top = B (k + 1) from rfl, ← hik, ← hi]; exact hyB
          exact absurd htop_le (not_le.2 (by rw [htop_eq]; exact lt_add_pos base coreBound_pos))
    · rcases hy.eq_or_lt with rfl | hyt
      · exact iff_of_true h2top ⟨Fin.last k, rfl⟩
      · refine iff_of_false (hnoShort y hBy hyt) ?_
        rintro ⟨i, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 i.isLt with hik | hik
        · have hle : B (i.val + 1) ≤ base := B_strictMono.monotone hik
          exact hBy.not_ge hle
        · exact hyt.ne (by rw [hik])
  · intro i y hy
    rcases Nat.lt_succ_iff_lt_or_eq.1 i.isLt with hik | hik
    · exact hI.no_rowOne_ep ⟨i.val, hik⟩ hy
    · rw [hik] at hy ⊢; exact hno1_top hy
  · intro j a b ha hab hb
    rcases Nat.lt_succ_iff_lt_or_eq.1 j.isLt with hjk | hjk
    · exact hI.blk_shift ⟨j.val, hjk⟩ ha hab hb
    · rw [hjk]; exact hblk_k ha hab hb
  · intro i u hu
    rcases Nat.lt_succ_iff_lt_or_eq.1 i.isLt with hik | hik
    · exact hI.uniq_pred ⟨i.val, hik⟩ hu
    · rw [hik] at hu ⊢; exact huniq_top hu

private theorem omegaInner_all (hR : presents (· ≤ 2) false rows) : ∀ k : ℕ, OmegaInner rows k
  | 0 => omegaInner_zero
  | k + 1 => omegaInner_step hR (omegaInner_all hR k)

/-- **Infinite (`ω`-branch) beyond-core `<₂`-fork at `coreBound * ω ^ ω`:**
for every `k : ℕ`, `rows 2 (coreBound * ω ^ ω) (coreBound * (ω ^ ω + (k + 1)))`. -/
theorem Lw_rowTwo_B (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    rows 2 Lw (B (k + 1)) :=
  ((omegaInner_all hR (k + 1)).targets_le
    (by rw [← B_zero]; exact B_strictMono (Nat.succ_pos k)) le_rfl).2 ⟨Fin.last k, rfl⟩

/-- Each fork target `B (k + 1)` has `Lw` as its unique proper `<₂`-predecessor. -/
theorem B_succ_unique_pred (hR : presents (· ≤ 2) false rows) (k : ℕ) {u : Ord}
    (hu : u < B (k + 1)) :
    rows 2 u (B (k + 1)) ↔ u = Lw :=
  (omegaInner_all hR (k + 1)).uniq_pred (Fin.last k) hu

/-- Each fork target `B (k + 1)` has no proper `<₁`-successor. -/
theorem B_succ_not_rowOne (hR : presents (· ≤ 2) false rows) (k : ℕ) {y : Ord}
    (hy : B (k + 1) < y) :
    ¬ rows 1 (B (k + 1)) y :=
  (omegaInner_all hR (k + 1)).no_rowOne_ep (Fin.last k) hy

/-- Every open block `(B k, B (k + 1))` shifts isomorphically to `(0, coreBound)`. -/
theorem B_block_shift (hR : presents (· ≤ 2) false rows) (k : ℕ) {a b : Ord}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < coreBound) :
    (rows 1 (B k + a) (B k + b) ↔ rows 1 a b) ∧
    (rows 2 (B k + a) (B k + b) ↔ rows 2 a b) :=
  (omegaInner_all hR (k + 1)).blk_shift (Fin.last k) ha hab hb

/-! ### 3. Limit `<₂`-target `Mw = coreBound * (ω ^ ω + ω)` and sharp `P₃` reach `Mw + 1` -/

/-- **First beyond-core `<₂`-limit target:** `rows 2 (coreBound * ω ^ ω) (coreBound * (ω ^ ω + ω))`. -/
theorem Lw_rowTwo_Mw (hR : presents (· ≤ 2) false rows) :
    rows 2 Lw Mw := by
  refine rowTwo_closed hR (by decide) (by decide) Lw_lt_Mw Mw_isSuccLimit fun y hy => ?_
  obtain ⟨k, hk⟩ := exists_B_gt_of_lt_Mw hy
  exact ⟨B (k + 1), hk.trans (B_strictMono (Nat.lt_succ_self k)), B_lt_Mw (k + 1), Lw_rowTwo_B hR k⟩

/-- **Exact `<₂`-targets of `Lw` through `Mw`:**
for `Lw < y ≤ Mw`, `rows 2 Lw y ↔ (∃ k : ℕ, y = B (k + 1)) ∨ y = Mw`. -/
theorem Lw_targets_le_Mw (hR : presents (· ≤ 2) false rows) {y : Ord}
    (hLy : Lw < y) (hyM : y ≤ Mw) :
    rows 2 Lw y ↔ (∃ k : ℕ, y = B (k + 1)) ∨ y = Mw := by
  rcases hyM.eq_or_lt with rfl | hlt
  · exact iff_of_true (Lw_rowTwo_Mw hR) (Or.inr rfl)
  · obtain ⟨k, hk⟩ := exists_B_gt_of_lt_Mw hlt
    rw [(omegaInner_all hR k).targets_le hLy hk.le]
    constructor
    · rintro ⟨i, rfl⟩; exact Or.inl ⟨i.val, rfl⟩
    · rintro (⟨m, rfl⟩ | rfl)
      · have hmk : m + 1 < k := B_strictMono.lt_iff_lt.1 hk
        exact ⟨⟨m, by omega⟩, rfl⟩
      · exact absurd rfl hlt.ne

/-- Every `u ∈ (Lw, Mw)` has `¬ rows 1 u z` for all `z ≥ Mw`. -/
theorem not_rowOne_of_lt_Mw (hR : presents (· ≤ 2) false rows) {u z : Ord}
    (hLu : Lw < u) (huM : u < Mw) (hMz : Mw ≤ z) :
    ¬ rows 1 u z := by
  obtain ⟨k, hk⟩ := exists_B_gt_of_lt_Mw huM
  exact (omegaInner_all hR k).no_rowOne_above hR hLu hk.le ((B_lt_Mw k).trans_le hMz)

/-- **`Mw = coreBound * (ω ^ ω + ω)` has `Lw` as its unique proper `<₂`-predecessor.** -/
theorem Mw_unique_pred (hR : presents (· ≤ 2) false rows) {u : Ord} (hu : u < Mw) :
    rows 2 u Mw ↔ u = Lw := by
  constructor
  · intro h2u
    rcases lt_trichotomy u Lw with huL | rfl | hLu
    · exact absurd h2u (Lw_no_rowTwo_crossing hR huL Lw_lt_Mw.le)
    · rfl
    · exact absurd (rows2_rows1 hR h2u) (not_rowOne_of_lt_Mw hR hLu hu le_rfl)
  · rintro rfl; exact Lw_rowTwo_Mw hR

private theorem finset_lt_B (F : Finset Ord) (hF : ∀ x ∈ F, x < Mw) :
    ∃ k : ℕ, ∀ x ∈ F, x < B k := by
  induction F using Finset.induction with
  | empty => exact ⟨0, fun _ h => absurd h (by simp)⟩
  | @insert a s _ ih =>
    obtain ⟨k1, hk1⟩ := exists_B_gt_of_lt_Mw (hF a (Finset.mem_insert_self a s))
    obtain ⟨k2, hk2⟩ := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
    refine ⟨max k1 k2, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hk1.trans_le (B_strictMono.monotone (le_max_left k1 k2))
    · exact (hk2 x hx).trans_le (B_strictMono.monotone (le_max_right k1 k2))

/-- **First beyond-core `P₃` configuration:** `rows 1 Mw (Mw + 1)` holds unconditionally
(together with `Lw <₂ Mw`, this gives `Lw <₂ Mw <₁ Mw + 1`). -/
theorem Mw_rowOne_succ (hR : presents (· ≤ 2) false rows) :
    rows 1 Mw (Mw + 1) := by
  rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection]
  refine ⟨(lt_add_one Mw).le, fun F hF => ?_⟩
  obtain ⟨k, hk⟩ := finset_lt_B (F.filter (· < Mw)) (fun x hx => (Finset.mem_filter.1 hx).2)
  let f : Ord → Ord := fun x => if x < Mw then x else B (k + 1)
  refine ⟨f, fun x hx => ?_, fun x _ hxM => if_pos hxM, ?_⟩
  · dsimp only [f]
    split_ifs with hxM
    · exact hxM
    · exact B_lt_Mw (k + 1)
  · refine preservesPattern_of_lt hR fun x hx y hy hxy => ?_
    have hy_lt : y < Mw + 1 := hF y hy
    rcases lt_or_ge x Mw with hxM | hMx
    · have hxB : x < B k := hk x (Finset.mem_filter.2 ⟨hx, hxM⟩)
      rcases lt_or_ge y Mw with hyM | hMy
      · simp only [f, if_pos hxM, if_pos hyM]
        exact ⟨hxy, trivial, trivial⟩
      · have hy_eq : y = Mw := le_antisymm (Order.lt_add_one_iff.1 hy_lt) hMy
        subst hy_eq
        simp only [f, if_pos hxM, if_neg (lt_irrefl Mw)]
        have hlt_B : x < B (k + 1) := hxB.trans (B_strictMono (Nat.lt_succ_self k))
        have h1 : rows 1 x (B (k + 1)) ↔ rows 1 x Mw := by
          rcases lt_trichotomy x Lw with hxL | rfl | hLx
          · exact Lw_const_lt hR hxL (Lw_le_B (k + 1)) Lw_lt_Mw.le
          · exact iff_of_true (Lw_rowOne_all hR (Lw_le_B (k + 1))) (Lw_rowOne_all hR Lw_lt_Mw.le)
          · exact iff_of_false
              ((omegaInner_all hR k).no_rowOne_above hR hLx hxB.le (B_strictMono (Nat.lt_succ_self k)))
              (not_rowOne_of_lt_Mw hR hLx hxM le_rfl)
        have h2 : rows 2 x (B (k + 1)) ↔ rows 2 x Mw := by
          rw [B_succ_unique_pred hR k hlt_B, Mw_unique_pred hR hxM]
        exact ⟨hlt_B, h1, h2⟩
    · have hx_eq : x = Mw := le_antisymm (Order.lt_add_one_iff.1 (hxy.trans hy_lt)) hMx
      have hy_eq : y = Mw := le_antisymm (Order.lt_add_one_iff.1 hy_lt) (hMx.trans hxy.le)
      exact absurd (hx_eq.trans hy_eq.symm) hxy.ne

/-- **Sharp `<₁`-reach of `Mw`:** for every `z > Mw + 1`, `¬ rows 1 Mw z`. -/
theorem Mw_not_rowOne_above_succ (hR : presents (· ≤ 2) false rows) {z : Ord}
    (hz : Mw + 1 < z) :
    ¬ rows 1 Mw z := by
  intro h1
  rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection] at h1
  let F : Finset Ord := {Lw, Mw, Mw + 1}
  have hF : ∀ x ∈ F, x < z := by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (Lw_lt_Mw.trans (lt_add_one Mw)).trans hz
    · exact (lt_add_one Mw).trans hz
    · exact hz
  obtain ⟨f, hmaps, hfix, hpres⟩ := h1.2 F hF
  let u := f Mw
  let v := f (Mw + 1)
  have hLw_mem : Lw ∈ F := by simp [F]
  have hMw_mem : Mw ∈ F := by simp [F]
  have hMw1_mem : Mw + 1 ∈ F := by simp [F]
  have huM : u < Mw := hmaps Mw hMw_mem
  have hLu : Lw < u := by
    have hlt := (hpres.2.1 Lw hLw_mem Mw hMw_mem).2 Lw_lt_Mw
    rwa [hfix Lw hLw_mem Lw_lt_Mw] at hlt
  have huv : u < v := (hpres.2.1 Mw hMw_mem (Mw + 1) hMw1_mem).2 (lt_add_one Mw)
  have h2Lu : rows 2 Lw u := by
    have hr := (hpres.2.2.2 Lw hLw_mem Mw hMw_mem).2 ((RnWilken313.agree hR).2 ▸ Lw_rowTwo_Mw hR)
    rw [hfix Lw hLw_mem Lw_lt_Mw, ← (RnWilken313.agree hR).2] at hr
    exact hr
  have h1uv : rows 1 u v := by
    have hr := (hpres.2.2.1 Mw hMw_mem (Mw + 1) hMw1_mem).2
      ((RnWilken313.agree hR).1 ▸ Mw_rowOne_succ hR)
    rwa [← (RnWilken313.agree hR).1] at hr
  rcases (Lw_targets_le_Mw hR hLu huM.le).1 h2Lu with ⟨k, hk⟩ | hEq
  · rw [hk] at huv h1uv
    exact B_succ_not_rowOne hR k huv h1uv
  · exact huM.ne hEq

/-! ### 4. Pure-`R₂` cofinal-`<₂`-predecessor bound and Pure-`R₃` transfer (Lineages II-7) -/

/-- **Pure-`R₂` bound past `coreBound * (ω ^ ω + ω) + 1`:** every `y > 0` with cofinal
`<₂`-predecessors in canonical pure `R₂` (`S2`) satisfies `Mw + 1 < y`. -/
theorem Mw_add_one_lt_of_cofinal_rowTwo {y : Ord} (hy0 : 0 < y)
    (hcof : ∀ q < y, ∃ x, q < x ∧ x < y ∧ S2 2 x y) :
    Mw + 1 < y := by
  by_contra hle
  have hy_le : y ≤ Mw + 1 := not_lt.1 hle
  rcases hy_le.eq_or_lt with rfl | hyM_le
  · obtain ⟨x, -, hxlt, hx2⟩ := hcof 0 (Mw_isSuccLimit.bot_lt.trans (lt_add_one Mw))
    have hlim := RnAllRowCore313.strict_row_target_isLimit S2_presents
      (by decide : 2 ≤ 2) le_rfl (by decide : 2 ≤ 2) hxlt hx2
    rw [← Order.succ_eq_add_one] at hlim
    exact Order.not_isSuccLimit_succ Mw hlim
  · have hyM : y ≤ Mw := Order.lt_add_one_iff.1 hyM_le
    rcases hyM.eq_or_lt with rfl | hyM_lt
    · obtain ⟨x, hxgt, hxlt, hx2⟩ := hcof Lw Lw_lt_Mw
      exact hxgt.ne' ((Mw_unique_pred S2_presents hxlt).1 hx2)
    · rcases le_or_gt y Lw with hyL | hLy
      · exact (coreBound_mul_omega_pow_omega_lt_of_cofinal_rowTwo hy0 hcof).not_ge hyL
      · obtain ⟨k, hk⟩ := exists_B_gt_of_lt_Mw hyM_lt
        rcases decompose_blocks k hLy hk.le with ⟨j, rfl⟩ | ⟨j, b, hb0, hbc, rfl⟩
        · obtain ⟨x, hxgt, hxlt, hx2⟩ := hcof Lw (by
            change Lw < B (j.val + 1); rw [← B_zero]; exact B_strictMono (Nat.succ_pos j.val))
          exact hxgt.ne' ((B_succ_unique_pred S2_presents j.val hxlt).1 hx2)
        · have hbcof : ∀ q < b, ∃ a, q < a ∧ a < b ∧ S2 2 a b := by
            intro q hqb
            have hqlt : B j.val + q < B j.val + b := (add_lt_add_iff_left (B j.val)).2 hqb
            obtain ⟨x, hxgt, hxlt, hx2⟩ := hcof (B j.val + q) hqlt
            let a := x - B j.val
            have hxa : B j.val + a = x := Ordinal.add_sub_cancel_of_le (le_self_add.trans hxgt.le)
            have hqa : q < a := by rw [← add_lt_add_iff_left (B j.val), hxa]; exact hxgt
            have hab : a < b := by rw [← add_lt_add_iff_left (B j.val), hxa]; exact hxlt
            have ha0 : 0 < a := lt_of_le_of_lt zero_le hqa
            rw [← hxa] at hx2
            exact ⟨a, hqa, hab, (B_block_shift S2_presents j.val ha0 hab.le hbc).2.1 hx2⟩
          exact (coreBound_lt_of_cofinal_rowTwo hb0 hbcof).not_ge hbc.le

/-- **Pure-`R₃` `<₃`-source bound past `coreBound * (ω ^ ω + ω) + 1` (Lineages II-7):**
in every pure-`R₃` presentation `R`, every proper `<₃`-source `a` satisfies `Mw + 1 < a`. -/
theorem Mw_add_one_lt_third_source {R : Rows} (hR : presents (· ≤ 3) false R)
    {a c : Ord} (hac : a < c) (h : R 3 a c) :
    Mw + 1 < a := by
  have hge : Mw + 2 ≤ a := by
    apply third_source_ge_of_pureR2 hR _ hac h
    intro b hblim hb
    obtain ⟨y, hy0, hyb, hycof⟩ := hb 0 hblim.bot_lt
    have hlt : Mw + 1 < b := (Mw_add_one_lt_of_cofinal_rowTwo hy0 hycof).trans hyb
    rw [show Mw + 2 = Order.succ (Mw + 1) by rw [Order.succ_eq_add_one, add_assoc]; norm_num]
    exact Order.succ_le_of_lt hlt
  have h12 : Mw + 1 < Mw + 2 := (add_lt_add_iff_left Mw).2 (by norm_num)
  exact h12.trans_le hge

/-- No `<₃`-target lies at or below `Mw + 2`. -/
theorem rowTargets3_above_Mw_add_two {R : Rows} (hR : presents (· ≤ 3) false R) :
    RowTargetsAbove R 3 (Mw + 2) := fun _ _ hac h => by
  rw [show Mw + 2 = Order.succ (Mw + 1) by rw [Order.succ_eq_add_one, add_assoc]; norm_num]
  exact Order.succ_le_of_lt ((Mw_add_one_lt_third_source hR hac h).trans hac)

/-- **Pure-`R₃` / pure-`R₂` agreement through `Mw + 2 = coreBound * (ω ^ ω + ω) + 2` (II-7).** -/
theorem agreement_through_Mw_add_two {R : Rows} (hR : presents (· ≤ 3) false R) :
    ∀ b, b ≤ Mw + 2 → ∀ k, k ≤ 2 → ∀ a, (R k a b ↔ S2 k a b) :=
  lower_two_agreement_of_rowTargets hR (rowTargets3_above_Mw_add_two hR)

/-- **Infinite beyond-core `<₂`-fork in every pure-`R₃` presentation (II-7):**
`∀ k : ℕ, R 2 (coreBound * ω ^ ω) (coreBound * (ω ^ ω + (k + 1)))`. -/
theorem omega_fork_in_R3 {R : Rows} (hR : presents (· ≤ 3) false R) (k : ℕ) :
    R 2 Lw (B (k + 1)) := by
  have hle : B (k + 1) ≤ Mw + 2 :=
    (B_lt_Mw (k + 1)).le.trans (le_self_add)
  exact (agreement_through_Mw_add_two hR _ hle 2 le_rfl _).2 (Lw_rowTwo_B S2_presents k)

/-- **First beyond-core `<₂`-limit target in every pure-`R₃` presentation (II-7):**
`R 2 (coreBound * ω ^ ω) (coreBound * (ω ^ ω + ω))`. -/
theorem limit_target_in_R3 {R : Rows} (hR : presents (· ≤ 3) false R) :
    R 2 Lw Mw :=
  (agreement_through_Mw_add_two hR Mw le_self_add 2 le_rfl _).2 (Lw_rowTwo_Mw S2_presents)

/-- **First beyond-core `P₃` configuration in every pure-`R₃` presentation (II-7):**
`R 2 Lw Mw ∧ R 1 Mw (Mw + 1)`. -/
theorem first_beyond_core_P3_in_R3 {R : Rows} (hR : presents (· ≤ 3) false R) :
    R 2 Lw Mw ∧ R 1 Mw (Mw + 1) := by
  refine ⟨limit_target_in_R3 hR, ?_⟩
  have hle : Mw + 1 ≤ Mw + 2 := (add_le_add_iff_left Mw).2 (by norm_num)
  exact (agreement_through_Mw_add_two hR (Mw + 1) hle 1 (by decide) _).2 (Mw_rowOne_succ S2_presents)

/-- **Global sharp `<₁`-reach of `Mw` in every pure-`R₃` presentation (II-7):**
for every `z > Mw + 1`, `¬ R 1 Mw z`. -/
theorem Mw_not_rowOne_above_succ_in_R3 {R : Rows} (hR : presents (· ≤ 3) false R) {z : Ord}
    (hz : Mw + 1 < z) :
    ¬ R 1 Mw z := by
  intro h1
  have h2z : Mw + 2 ≤ z := by
    rw [show Mw + 2 = Order.succ (Mw + 1) by rw [Order.succ_eq_add_one, add_assoc]; norm_num]
    exact Order.succ_le_of_lt hz
  have h1_two : R 1 Mw (Mw + 2) :=
    rowOne_between hR (by decide) le_self_add h2z h1
  have hS2 : S2 1 Mw (Mw + 2) :=
    (agreement_through_Mw_add_two hR (Mw + 2) le_rfl 1 (by decide) _).1 h1_two
  exact Mw_not_rowOne_above_succ S2_presents ((add_lt_add_iff_left Mw).2 (by norm_num)) hS2

end LogicUnity.CrossRepo.RnBeyondCoreOmegaFork

#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.L_block_shift
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.Lw_rowOne_all
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.Lw_rowTwo_B
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.B_succ_unique_pred
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.B_succ_not_rowOne
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.B_block_shift
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.Lw_rowTwo_Mw
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.Lw_targets_le_Mw
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.Mw_unique_pred
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.Mw_rowOne_succ
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.Mw_not_rowOne_above_succ
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.Mw_add_one_lt_of_cofinal_rowTwo
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.Mw_add_one_lt_third_source
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.rowTargets3_above_Mw_add_two
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.agreement_through_Mw_add_two
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.omega_fork_in_R3
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.limit_target_in_R3
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.first_beyond_core_P3_in_R3
#print axioms LogicUnity.CrossRepo.RnBeyondCoreOmegaFork.Mw_not_rowOne_above_succ_in_R3
