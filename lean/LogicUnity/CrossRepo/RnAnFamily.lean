import LogicUnity.CrossRepo.RnAnFamilyCode

/-!
# The `A n` family calibrated for every `n` (pure R₂)

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-AN-FAMILY-draft.md`.
Blueprint: Gemini `processed/2026-12-14-rn-hard-wall-shift-and-an-family-blueprint.md`
Thm 3, hand-checked in A-R1033.  Setting: `presents (· ≤ 2) false rows` alone.

Least roots `W 0 = ε₀`, `W (n+1) = (W n + D n)·ω`, top offsets `D n = w + e + n`, values
`val n = W n + D n`.  **`level`**: for every `n`,

* `W n` is an open wall and `[W n, W n + w + e] ≅ [ε₀, P]` (`isoE_of_walls`, via
  `iso_of_zero`); for `n ≥ 1`, `[W n, W n + D (n-1)] ≅ [W (n-1), val (n-1)]`
  (`iso_of_zero` with `X = W n`, `Y = W (n-1)`);
* `W n ≤₁ W n + c` for all `c ≤ D n`, and `W n` is no row-two source there;
* every positive cover of `A n` has root `≥ W n` (block law at the hard wall `val (n-1)`);
* `val n` is a hard wall (`RnHardWall.hardWall_of_valueIs`).

Consequences (`an_valueIs`, `an_isLeast`, `an_exact`): `valueIs rows 2 (anCode n) (val n)`,
with pointwise least positive cover `(W n, W n + w, W n + w + e, …, W n + w + e + n)`, which is
an exact signed realization.  Numerically (`W_succ_eq`, `val_succ_eq`):
`W (n+1) = ε₀·ω^(n+2)` and `val (n+1) = ε₀·(ω^(n+2) + ω + 1) + (n+1)`, i.e. A-R1033's
`ε₀·(ω^(n+1)+ω+1)+n` for `n ≥ 1`; `val 0 = ε₀·(ω+1)` (`A 0` is `K`).  The values are strictly
increasing (`val_strictMono`) with supremum `ε₀·ω^ω` (`val_isLUB`, `iSup_val`).
-/

namespace LogicUnity.CrossRepo.RnAnFamily

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e
local notation "wT" => LogicUnity.CrossRepo.RnTopPoint.w

/-! ### 1. The ordinals -/

/-- Offset of the top point: `D n = w + e + n`. -/
noncomputable def D (n : ℕ) : Ord := wT + eT + n

/-- Least roots: `W 0 = ε₀`, `W (n+1) = (W n + D n)·ω`. -/
noncomputable def W : ℕ → Ord
  | 0 => eT
  | n + 1 => (W n + D n) * ω

/-- The value (least top) of `A n`. -/
noncomputable def val (n : ℕ) : Ord := W n + D n

theorem W_succ (n : ℕ) : W (n + 1) = val n * ω := rfl

theorem D_succ (n : ℕ) : D (n + 1) = D n + 1 := by
  rw [D, D, Nat.cast_succ]
  exact (add_assoc _ _ _).symm

theorem W_pos : ∀ n, 0 < W n
  | 0 => RnTopPoint.e_pos
  | n + 1 => mul_pos ((W_pos n).trans_le le_self_add) omega0_pos

theorem val_pos (n : ℕ) : 0 < val n := (W_pos n).trans_le le_self_add

theorem val_lt_W_succ (n : ℕ) : val n < W (n + 1) := by
  rw [W_succ]
  simpa using (mul_lt_mul_iff_right₀ (val_pos n)).2 one_lt_omega0

theorem W_le_val (n : ℕ) : W n ≤ val n := le_self_add

theorem e_le_W : ∀ n, eT ≤ W n
  | 0 => le_rfl
  | n + 1 => (e_le_W n).trans ((W_le_val n).trans (val_lt_W_succ n).le)

theorem P_le_val (n : ℕ) : P ≤ val n := by
  calc P = eT + (wT + eT) := e_add_we.symm
    _ ≤ W n + (wT + eT) := add_le_add (e_le_W n) le_rfl
    _ ≤ W n + (wT + eT + n) := (add_le_add_iff_left _).2 le_self_add

theorem val_strictMono : StrictMono val :=
  strictMono_nat_of_lt_succ fun n => (val_lt_W_succ n).trans_le (W_le_val (n + 1))

/-! ### 2. The level invariant -/

/-- Everything known at level `n`. -/
structure Level (rows : Rows) (n : ℕ) : Prop where
  open_ : OpenWall rows (W n)
  iso : IsoBelow rows (W n) eT (wT + eT + 1)
  reach : ∀ c ≤ D n, rows 1 (W n) (W n + c)
  nr2 : ∀ c, 0 < c → c ≤ D n → ¬ rows 2 (W n) (W n + c)
  root : ∀ g, ACov rows n g → W n ≤ g 0
  wall : HardWall rows (val n)

theorem level_zero (hR : presents (· ≤ 2) false rows) : Level rows 0 := by
  have hD : D 0 = wT + eT := by simp [D]
  have hiso : IsoBelow rows eT eT (wT + eT + 1) := fun _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩
  refine ⟨openWall_e hR, hiso, fun c hc => rows1_e hR (hD ▸ hc),
    fun c hc0 hc => not_rows2_e hR hc0, fun g hg => ?_, ?_⟩
  · by_contra hlt
    have hP := pairTargets_P hR _ _ (hg.1 1 (by omega)) hg.2.2
    exact openWall_e hR (g 0) (not_le.1 hlt) (g 2) (e_le_P.trans hP) hg.2.1
  · have : val 0 = P := by rw [val, W, hD, e_add_we]; rfl
    rw [this]
    exact hardWall_P hR

theorem level_succ (hR : presents (· ≤ 2) false rows) {n : ℕ} (L : Level rows n) :
    Level rows (n + 1) := by
  have hH0 := val_pos n
  -- hard walls `val n · k` below `W (n+1) = val n · ω`
  have hk : ∀ γ < W (n + 1), ∃ k : ℕ, γ < val n * k ∧ HardWall rows (val n * k) ∧
      val n * k + val n + 1 ≤ W (n + 1) := by
    intro γ hγ
    obtain ⟨k, hk⟩ := exists_mul_above hγ
    refine ⟨k, hk, hardWall_mul hR L.wall k, ?_⟩
    rw [← mul_add_one, ← Nat.cast_succ]
    exact Order.add_one_le_of_lt (mul_nat_lt_mul_omega hH0 _)
  have hWalls : Walls rows (W (n + 1)) := by
    intro γ hγ
    obtain ⟨k, hγk, hwall, hroom⟩ := hk γ hγ
    refine ⟨val n * k, hγk, hwall, ?_⟩
    exact (((add_le_add_iff_left _).2 (P_le_val n)).trans_lt (lt_add_one _)).trans_le hroom
  have hopen := hWalls.openWall
  have hiso := isoE_of_walls hR (W_pos _) hWalls
  have hlim : ∀ z, z + 1 ≠ W (n + 1) := mul_omega_not_succ hH0
  have hnr2 : ∀ c, 0 < c → c ≤ D (n + 1) → ¬ rows 2 (W (n + 1)) (W (n + 1) + c) :=
    fun c hc0 hc => nr2_of_iso hR hiso hlim hc0 hc
  have hwallsδ : ∀ c ≤ D n + 1, ∀ γ < W (n + 1),
      ∃ K, γ < K ∧ HardWall rows K ∧ K + W n + c ≤ W (n + 1) := by
    intro c hc γ hγ
    obtain ⟨k, hγk, hwall, hroom⟩ := hk γ hγ
    refine ⟨val n * k, hγk, hwall, le_trans ?_ hroom⟩
    rw [add_assoc, add_assoc, val, add_assoc (W n) (D n)]
    exact (add_le_add_iff_left _).2 ((add_le_add_iff_left _).2 hc)
  -- `[W (n+1), W (n+1) + D n] ≅ [W n, val n]`
  have hisoW : IsoBelow rows (W (n + 1)) (W n) (D n + 1) := by
    apply iso_of_zero hR hopen L.open_
    intro c hc hI
    refine ⟨iff_of_true (rows1_of_limit_walls hR (W_pos n) (W_pos _)
      (hwallsδ c (hc.trans le_self_add)) hI) (L.reach c hc), ?_⟩
    rcases eq_zero_or_pos c with rfl | hc0
    · simp only [add_zero]
      exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
    · exact iff_of_false (hnr2 c hc0 (hc.trans (by rw [D_succ]; exact le_self_add)))
        (L.nr2 c hc0 hc)
  have hreach : ∀ c ≤ D (n + 1), rows 1 (W (n + 1)) (W (n + 1) + c) := by
    intro c hc
    rw [D_succ] at hc
    exact rows1_of_limit_walls hR (W_pos n) (W_pos _) (hwallsδ c hc) (IsoBelow.mono hisoW hc)
  have hroot : ∀ g, ACov rows (n + 1) g → W (n + 1) ≤ g 0 := by
    intro g hg
    refine ge_mul_omega hR L.wall (m := n + 1 + 2) (Q := ACov rows (n + 1))
      (fun K g hK hKg h => h.shift hR hK hKg) ?_ hg
      (fun i hi => chain_le hg.1 (Nat.zero_le _) hi) hg.2.1
    intro g' hg' htop
    have h0 := L.root g' (hg'.restrict hR)
    have h2 := pf_of_iso hR L.iso (h0.trans (hg'.1 0 (by omega)).le) (hg'.1 1 (by omega))
      hg'.2.2
    have h3 := (add_le_add h2 (le_refl ((n + 1 : ℕ) : Ord))).trans (hg'.top.trans htop)
    simp only [val, D, Nat.cast_succ, ← add_assoc] at h3
    exact (not_le.2 (lt_add_one _)) h3
  refine ⟨hopen, hiso, hreach, hnr2, hroot, ?_⟩
  exact RnHardWall.hardWall_of_valueIs hR (show (1 : ℕ) ≤ 2 by decide)
    (fun k _ hk => hk) (anCode_pattern (n + 1))
    (calib_valueIs hR hopen hiso (hreach _ le_rfl) hroot)

/-- **The level invariant holds for every `n`.** -/
theorem level (hR : presents (· ≤ 2) false rows) : ∀ n, Level rows n
  | 0 => level_zero hR
  | n + 1 => level_succ hR (level hR n)

/-! ### 3. The calibration of `A n` -/

/-- **Value of `A n`**: `valueIs rows 2 (anCode n) (val n)`, every `n`. -/
theorem an_valueIs (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    valueIs rows 2 (anCode n) (val n) :=
  calib_valueIs hR (level hR n).open_ (level hR n).iso ((level hR n).reach _ le_rfl)
    (level hR n).root

/-- **Least cover of `A n`**: `(W n, W n + w, W n + w + e, …, W n + w + e + n)`. -/
theorem an_isLeast (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    IsLeast {f | covers rows 2 (anCode n) f} (ofN n (mu (W n))) :=
  calib_isLeast hR (level hR n).open_ (level hR n).iso ((level hR n).reach _ le_rfl)
    (level hR n).root

/-- **Exactness**: the least cover is an exact signed realization through row two. -/
theorem an_exact (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    RnRow1Exactness.ExactThrough rows 2 (anCode n) (ofN n (mu (W n))) :=
  calib_exact hR (level hR n).open_ (level hR n).iso ((level hR n).reach _ le_rfl)
    (level hR n).nr2

/-- **Hard wall** at every value. -/
theorem an_hardWall (hR : presents (· ≤ 2) false rows) (n : ℕ) : HardWall rows (val n) :=
  (level hR n).wall

/-- The root never reaches past the value (exactness horizon `val n + 1`). -/
theorem an_horizon (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    ¬ rows 1 (W n) (val n + 1) :=
  (level hR n).wall _ (W_le_val n) _ (lt_add_one _)

/-! ### 4. The numbers -/

/-- `A ≤ a ≤ A + A` forces `a·ω = A·ω`. -/
theorem mul_omega_of_le_two {A a : Ord} (h1 : A ≤ a) (h2' : a ≤ A + A) : a * ω = A * ω := by
  have h2 : a ≤ A * 2 := by
    rwa [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]
  apply le_antisymm
  · calc a * ω ≤ A * 2 * ω := mul_le_mul' h2 le_rfl
      _ = A * ω := by rw [mul_assoc, show ((2 : Ord) * ω) = ω from by
            exact_mod_cast natCast_mul_omega0 (n := 2) (by norm_num)]
  · exact mul_le_mul' h1 le_rfl

theorem W_one : W 1 = eT * ω ^ 2 := by
  have hP : val 0 = wT + eT := by rw [val, W, D, Nat.cast_zero, add_zero, e_add_we]
  rw [W_succ, hP, mul_omega_of_le_two le_self_add, pow_two, ← mul_assoc]
  · exact (add_le_add_iff_left _).2 RnTopPoint.e_lt_w.le

theorem D_lt_wω (n : ℕ) : D n < wT * ω := by
  have hn : ((n : ℕ) : Ord) < wT * ω :=
    (natCast_lt_omega0 n).trans_le (by
      simpa using (mul_le_mul' (show (1 : Ord) ≤ wT from
        Order.one_le_iff_pos.2 RnTopPoint.w_pos) (le_refl ω)))
  exact RnTopPoint.add_lt_wω (RnTopPoint.add_lt_wω RnTopPoint.w_lt_wω
    (RnTopPoint.e_lt_w.trans RnTopPoint.w_lt_wω)) hn

/-- **`W (n+1) = ε₀·ω^(n+2)`.** -/
theorem W_succ_eq : ∀ n : ℕ, W (n + 1) = eT * ω ^ (n + 2)
  | 0 => W_one
  | n + 1 => by
    have ih := W_succ_eq n
    have hwω : wT * ω ≤ W (n + 1) := by
      rw [ih, show wT * ω = eT * ω ^ 2 by rw [pow_two, ← mul_assoc], ← opow_natCast,
        ← opow_natCast]
      exact mul_le_mul' le_rfl
        (opow_le_opow_right omega0_pos (by exact_mod_cast (show 2 ≤ n + 2 by omega)))
    rw [W_succ, val, mul_omega_of_le_two le_self_add, ih, mul_assoc, ← pow_succ,
      show n + 2 + 1 = n + 1 + 2 by omega]
    exact (add_le_add_iff_left _).2 ((D_lt_wω _).le.trans hwω)

/-- **`val (n+1) = ε₀·(ω^(n+2) + ω + 1) + (n+1)`** (A-R1033's `ε₀·(ω^(n+1)+ω+1)+n`, `n ≥ 1`). -/
theorem val_succ_eq (n : ℕ) :
    val (n + 1) = eT * (ω ^ (n + 2) + ω + 1) + ((n + 1 : ℕ) : Ord) := by
  rw [val, W_succ_eq, D, mul_add, mul_add, mul_one, add_assoc, add_assoc, add_assoc]

/-- `A 0` is `K`: `val 0 = ε₀·(ω+1)`. -/
theorem val_zero : val 0 = eT * (ω + 1) := by
  rw [val, W, D, Nat.cast_zero, add_zero, e_add_we, mul_add_one]

/-- Agreement with the unconditional `A1` calibration of `RnTopPointUnconditional`. -/
theorem val_one : val 1 = wT * ω + wT + eT + 1 := by
  rw [val, W_one, D, Nat.cast_one, pow_two, ← mul_assoc, add_assoc, add_assoc, add_assoc]

theorem val_lt_sup (n : ℕ) : val n < eT * ω ^ ω := by
  refine (val_lt_W_succ n).trans_le ?_
  rw [W_succ_eq, ← opow_natCast]
  exact mul_le_mul' le_rfl (opow_le_opow_right omega0_pos (natCast_lt_omega0 _).le)

/-- **Supremum.** `sup_n val n = ε₀·ω^ω`. -/
theorem val_isLUB : IsLUB (Set.range val) (eT * ω ^ ω) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨n, rfl⟩; exact (val_lt_sup n).le
  · by_contra hlt
    push Not at hlt
    obtain ⟨c, hc, hbc⟩ := (lt_mul_iff_of_isSuccLimit
      (isSuccLimit_opow one_lt_omega0 isSuccLimit_omega0)).1 hlt
    obtain ⟨c', hc', hcc'⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).1 hc
    obtain ⟨m, rfl⟩ := lt_omega0.1 hc'
    have h1 : b < W (m + 1) := by
      rw [W_succ_eq, ← opow_natCast]
      refine hbc.trans ?_
      apply (mul_lt_mul_iff_right₀ RnTopPoint.e_pos).2
      exact hcc'.trans ((opow_lt_opow_iff_right one_lt_omega0).2 (by exact_mod_cast (by omega)))
    exact (not_le.2 (h1.trans_le (W_le_val _))) (hb ⟨m + 1, rfl⟩)

theorem iSup_val : ⨆ n, val n = eT * ω ^ ω :=
  val_isLUB.ciSup_eq

end LogicUnity.CrossRepo.RnAnFamily

#print axioms LogicUnity.CrossRepo.RnAnFamily.level
#print axioms LogicUnity.CrossRepo.RnAnFamily.an_valueIs
#print axioms LogicUnity.CrossRepo.RnAnFamily.an_isLeast
#print axioms LogicUnity.CrossRepo.RnAnFamily.an_exact
#print axioms LogicUnity.CrossRepo.RnAnFamily.W_succ_eq
#print axioms LogicUnity.CrossRepo.RnAnFamily.val_succ_eq
#print axioms LogicUnity.CrossRepo.RnAnFamily.iSup_val
