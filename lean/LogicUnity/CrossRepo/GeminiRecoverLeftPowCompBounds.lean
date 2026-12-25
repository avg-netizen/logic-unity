import LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance
import Proofs.III25.PrefixChecker

/-!
# RECOVER: Sharp Left-Power vs. Composition-Power `κ`-Orbit Bounds and Infinite Named-Coincidence Family

Advances Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) and Row 24 (two-point `RECOVER`) of
`BLOCKED-OPUS56.md`, directly addressing the first open unequal-shift family
`{leftPow w m, compPow w r}` (`m ≥ 4`, `1 ≤ r < m`, `N:integrate-gemini-10` §2) with general,
stage-independent (`∀ n`), `Leveled`-free laws across arbitrary limit ranks `o, o'`,
arbitrary strong movers `z : Self ho`, `z' : Self ho'`, and arbitrary codes `w : Code`:

1. **Universal Left-Power `κ`-Step Inequality (`act_lp_kappa_le_step`, `act_lp_kappa_lt_step`)**:
   For every strong mover `g : Self ho` and all `m, k : ℕ`,
   `g_{m+1}(κ_k) ≤ g_m(κ_{k+1})` (strict whenever `crit g_m ≤ κ_k`).
2. **Global Strict Dominance from `κ`-Orbit Bounds (`act_lp_lt_cp_of_kappa_lt`)**:
   If `∀ k, g_{m+1}(κ_k) < κ_{k+d}` (`1 ≤ d`), then `g_{m+1}(x) < g^{r+1}(x)` for every
   `r ≥ d` and every `x ≥ crit g`, yielding unconditional all-`n` `Fin 2` invariance for
   `{leftPow w m, compPow w r}`.
3. **Sharp `κ`-Bounds and Uniform `r ≥ m - 4` Improvement**:
   - `m = 4` (`g_5`): `g_5(κ_k) < κ_{k+2}` (pure algebra, zero Laver tables) → all `r ≥ 2`
     settled (dropping threshold from `r ≥ 4` to `r ≥ 2`).
   - `m = 5` (`g_6`): `g_6(κ_k) < κ_{k+2}` → all `r ≥ 2` settled (dropping from `r ≥ 5`).
   - `m = 6` (`g_7`): `g_7(κ_k) < κ_{k+3}` → all `r ≥ 3` settled, AND `r = 1` coincides at `κ_1`
     (leaving only `r = 2` open for `m = 6`).
   - `m = 7` (`g_8`): `g_8(κ_k) < κ_{k+3}` → all `r ≥ 3` settled (dropping from `r ≥ 7`).
   - **All `m ≥ 7`**: `g_{m+1}(κ_k) < κ_{k + m - 4}` → all `r ≥ m - 4` settled (strictly
     improving `two_invariant_leftPow_vs_compPow_of_le`'s `r ≥ m` by `4` for every `m ≥ 7`).
4. **Universal Infinite Named-Coincidence Family (`two_invariant_leftPow_twoPow_sub_two_vs_compPow`)**:
   For every `r : ℕ`, letting `j = index (rightIter .gen (r + 1))`, `leftPow w (2 ^ j - 2)` and
   `compPow w r` coincide at `crit (eval w)` (`κ_0`), yielding unconditional all-`n` `Fin 2`
   invariance for all `r : ℕ` and `w : Code` (including `m = 14, r = 2` via `j = 4`),
   plus concrete `κ_0`/`κ_1` coincidences at `r = 1` for `m ∈ {6, 10, 12, 13}`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints GeminiRecoverCompCoinc
open GeminiRecoverSubThresholdDominance
open scoped Classical

universe u v w_u

/-! ## Section 1. Universal Left-Power `κ`-Step Laws and Dominance Criterion -/

section MoverStepLaws

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

/-- Left-nested self-application mover `g_{m+1} = eval Cmp g (leftPow .gen m)`. -/
noncomputable def lp (g : Self ho) (m : ℕ) : Self ho :=
  RealizeQiSource.eval Cmp g (leftPow .gen m)

/-- Composition power mover `g^{r+1} = eval Cmp g (compPow .gen r)`. -/
noncomputable def cp (g : Self ho) (r : ℕ) : Self ho :=
  RealizeQiSource.eval Cmp g (compPow .gen r)

theorem lp_zero (g : Self ho) : lp g 0 = g := rfl

theorem lp_succ (g : Self ho) (m : ℕ) : lp g (m + 1) = (Alg).app (lp g m) g := rfl

theorem eval_leftPow_eq_lp (z : Self ho) (w : Code) (m : ℕ) :
    RealizeQiSource.eval Cmp z (leftPow w m) = lp (RealizeQiSource.eval Cmp z w) m := by
  rw [← substCode_leftPow w m, eval_substCode Cmp z w (leftPow .gen m)]
  rfl

theorem eval_compPow_eq_cp (z : Self ho) (w : Code) (r : ℕ) :
    RealizeQiSource.eval Cmp z (compPow w r) = cp (RealizeQiSource.eval Cmp z w) r := by
  have h : substCode w (compPow .gen r) = compPow w r := by
    rw [substCode_compPow]; rfl
  rw [← h, eval_substCode Cmp z w (compPow .gen r)]
  rfl

/-- Fundamental application identity for left powers: `g_{m+1}(g_m(x)) = g_m(g(x))`. -/
theorem act_lp_app_eq (g : Self ho) (m : ℕ) (x : Set.Iio o) :
    (Alg).act (lp g (m + 1)) ((Alg).act (lp g m) x) = (Alg).act (lp g m) ((Alg).act g x) :=
  (Alg).act_app (lp g m) g x

/-- **Universal Left-Power `κ`-Step Inequality**: `g_{m+1}(κ_k) ≤ g_m(κ_{k+1})` for all `m, k`. -/
theorem act_lp_kappa_le_step (g : Self ho) (m k : ℕ) :
    (Alg).act (lp g (m + 1)) (kappa Alg g k) ≤ (Alg).act (lp g m) (kappa Alg g (k + 1)) := by
  have hle : kappa Alg g k ≤ (Alg).act (lp g m) (kappa Alg g k) :=
    ((Alg).act_strictMono (lp g m)).le_apply
  calc (Alg).act (lp g (m + 1)) (kappa Alg g k)
      ≤ (Alg).act (lp g (m + 1)) ((Alg).act (lp g m) (kappa Alg g k)) :=
        ((Alg).act_strictMono (lp g (m + 1))).monotone hle
    _ = (Alg).act (lp g m) ((Alg).act g (kappa Alg g k)) := act_lp_app_eq g m (kappa Alg g k)
    _ = (Alg).act (lp g m) (kappa Alg g (k + 1)) := rfl

/-- Strict `κ`-step inequality whenever `crit g_m ≤ κ_k`. -/
theorem act_lp_kappa_lt_step (g : Self ho) (m k : ℕ)
    (hcrit : (Alg).crit (lp g m) ≤ kappa Alg g k) :
    (Alg).act (lp g (m + 1)) (kappa Alg g k) < (Alg).act (lp g m) (kappa Alg g (k + 1)) := by
  have hlt : kappa Alg g k < (Alg).act (lp g m) (kappa Alg g k) :=
    act_gt_self_of_crit_le (lp g m) hcrit
  calc (Alg).act (lp g (m + 1)) (kappa Alg g k)
      < (Alg).act (lp g (m + 1)) ((Alg).act (lp g m) (kappa Alg g k)) :=
        (Alg).act_strictMono (lp g (m + 1)) hlt
    _ = (Alg).act (lp g m) ((Alg).act g (kappa Alg g k)) := act_lp_app_eq g m (kappa Alg g k)
    _ = (Alg).act (lp g m) (kappa Alg g (k + 1)) := rfl

/-- Stabilization of `lp g m` on `kappa Alg g k` for `k ≥ m`. -/
theorem act_lp_kappa_eq_of_ge (g : Self ho) (m k : ℕ) (hk : m ≤ k) :
    (Alg).act (lp g m) (kappa Alg g k) = kappa Alg g (k + 1) := by
  have h := eval_kappa_eventually_algebra Cmp g (leftPow .gen m) k
    (by rw [codeThreshold_leftPow_gen]; exact hk)
  simpa [lp, codeShift_leftPow, codeShift] using h

theorem act_cp_kappa (g : Self ho) (r k : ℕ) :
    (Alg).act (cp g r) (kappa Alg g k) = kappa Alg g (k + (r + 1)) :=
  act_eval_compPow_kappa Cmp g .gen r k

theorem crit_cp (g : Self ho) (r : ℕ) :
    (Alg).crit (cp g r) = (Alg).crit g :=
  crit_eval_compPow Cmp g .gen r

private theorem crit_rightIter_gen (g : Self ho) (k : ℕ) :
    (Alg).crit (RealizeQiSource.eval Cmp g (rightIter .gen k)) = kappa Alg g k :=
  crit_eval_rightIter Cmp g .gen k

/-- **Global Strict Dominance from a `κ`-Orbit Bound**:
    if `∀ k, g_{m+1}(κ_k) < κ_{k+d}`, then `g_{m+1}(x) < g^{r+1}(x)` for every `r ≥ d`
    and every `x ≥ crit g`. -/
theorem act_lp_lt_cp_of_kappa_lt (g : Self ho) (m d r : ℕ) (hdr : d ≤ r)
    (hbound : ∀ k : ℕ, (Alg).act (lp g m) (kappa Alg g k) < kappa Alg g (k + d))
    {x : Set.Iio o} (hx : (Alg).crit g ≤ x) :
    (Alg).act (lp g m) x < (Alg).act (cp g r) x := by
  have hex : ∃ n : ℕ, x < kappa Alg g n := orbit_cofinal g x
  let n := Nat.find hex
  have hn : x < kappa Alg g n := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0] at hn
    exact hx.not_gt hn
  let k := n - 1
  have hk_succ : k + 1 = n := by omega
  have hkx : kappa Alg g k ≤ x := not_lt.mp (Nat.find_min hex (show k < n by omega))
  have hxk1 : x < kappa Alg g (k + 1) := by rwa [hk_succ]
  calc (Alg).act (lp g m) x
      < (Alg).act (lp g m) (kappa Alg g (k + 1)) := (Alg).act_strictMono (lp g m) hxk1
    _ < kappa Alg g (k + 1 + d) := hbound (k + 1)
    _ ≤ kappa Alg g (k + (r + 1)) := (kappa_strictMono g).monotone (by omega)
    _ = (Alg).act (cp g r) (kappa Alg g k) := (act_cp_kappa g r k).symm
    _ ≤ (Alg).act (cp g r) x := ((Alg).act_strictMono (cp g r)).monotone hkx

end MoverStepLaws

/-! ## Section 2. Exact `residue` Formula for `leftPow .gen m` and Small-Table `index` Lemmas -/

section ResidueAndIndices

open RealizeQiComparison

/-- Exact residue of `leftPow .gen m` in the Laver table `A_n`: `(m % 2 ^ n) + 1`. -/
theorem residue_leftPow_gen (n : ℕ) : ∀ m : ℕ, residue n (leftPow .gen m) = m % 2 ^ n + 1
  | 0 => by simp [leftPow, residue, Nat.zero_mod]
  | m + 1 => by
    have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
    have ih := residue_leftPow_gen n m
    change value (2 ^ n) (residue n (leftPow .gen m)) 1 = (m + 1) % 2 ^ n + 1
    rw [ih]
    have hlt : m % 2 ^ n < 2 ^ n := Nat.mod_lt m hpow
    have hle : m % 2 ^ n + 1 ≤ 2 ^ n := by omega
    rcases hle.eq_or_lt with heq | hlt'
    · rw [heq, (value_source (2 ^ n)).top Nat.one_pos (by omega)]
      have hdiv := Nat.div_add_mod m (2 ^ n)
      have hm1 : m + 1 = 2 ^ n * (m / 2 ^ n + 1) := by
        rw [Nat.mul_succ]; omega
      rw [hm1, Nat.mul_mod_right]
    · rw [(value_source (2 ^ n)).first (Nat.succ_pos _) hlt']
      have hdiv := Nat.div_add_mod m (2 ^ n)
      have h1 : m + 1 = 2 ^ n * (m / 2 ^ n) + (m % 2 ^ n + 1) := by omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt']

theorem residue_leftPow_gen_eq_top_iff (n m : ℕ) :
    residue n (leftPow .gen m) = 2 ^ n ↔ 2 ^ n ∣ m + 1 := by
  rw [residue_leftPow_gen n m]
  have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
  have hlt : m % 2 ^ n < 2 ^ n := Nat.mod_lt m hpow
  constructor
  · intro heq
    have hdiv := Nat.div_add_mod m (2 ^ n)
    refine ⟨m / 2 ^ n + 1, ?_⟩
    rw [Nat.mul_succ]
    omega
  · rintro ⟨q, hq⟩
    have hq_pos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    have hm : m = 2 ^ n * (q - 1) + (2 ^ n - 1) := by
      have : 2 ^ n * q = 2 ^ n * (q - 1) + 2 ^ n := by
        cases q with
        | zero => omega
        | succ k => simp [Nat.mul_succ]
      omega
    rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ n - 1 < 2 ^ n)]
    omega

/-- `index H (leftPow .gen (2 ^ j - 1)) = j` for every `j : ℕ`. -/
theorem index_leftPow_twoPow_sub_one (H : Leveled) (j : ℕ) :
    index H (leftPow .gen (2 ^ j - 1)) = j := by
  have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have e : ∀ n : ℕ, n ≤ index H (leftPow .gen (2 ^ j - 1)) ↔ n ≤ j := by
    intro n
    rw [← zero_iff H n, residue_leftPow_gen_eq_top_iff n (2 ^ j - 1), Nat.sub_add_cancel hpow]
    exact ⟨fun hdvd => (pow_le_pow_iff_right₀ (by decide : 1 < 2)).mp
      (Nat.le_of_dvd (Nat.two_pow_pos j) hdvd), fun hle => pow_dvd_pow 2 hle⟩
  exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)

/-- Every even `m` gives `index H (leftPow .gen m) = 0`. -/
theorem index_leftPow_even (H : Leveled) {m : ℕ} (hm : Even m) :
    index H (leftPow .gen m) = 0 := by
  by_contra hne
  have h1 : 1 ≤ index H (leftPow .gen m) := Nat.pos_of_ne_zero hne
  have hdvd : 2 ^ 1 ∣ m + 1 :=
    (residue_leftPow_gen_eq_top_iff 1 m).mp ((zero_iff H 1 (leftPow .gen m)).mpr h1)
  rcases hm with ⟨k, rfl⟩
  rcases hdvd with ⟨q, hq⟩
  omega

private theorem index_gen (H : Leveled) : index H .gen = 0 :=
  index_leftPow_even H ⟨0, rfl⟩

/-- Helper to pin down `index H c = k` from two small `residue` checks. -/
private theorem index_eq_of_residue (H : Leveled) (c : Code) (k : ℕ)
    (hlo : residue k c = 2 ^ k) (hhi : residue (k + 1) c ≠ 2 ^ (k + 1)) :
    index H c = k := by
  have hge : k ≤ index H c := (zero_iff H k c).mp hlo
  have hlt : ¬ (k + 1 ≤ index H c) := fun h => hhi ((zero_iff H (k + 1) c).mpr h)
  omega

private theorem candidate_value {N a b out : ℕ} {T : Rows}
    (check : prefixesCheck N T = true)
    (ap : 0 < a) (aN : a < N) (bp : 0 < b) (bN : b ≤ N)
    (run : readTable N T a b = some out) :
    value N a b = out := by
  apply readTable_sound_given_rows (value_source N) ap aN.le bp bN _ run
  intro xs row
  exact prefix_sound (value_source N) check ap aN row

private def rows4 : Rows := #[
  #[], #[2, 4], #[3, 4], #[4], #[]
]

private def rows8 : Rows := #[
  #[], #[2, 4, 6, 8], #[3, 4, 7, 8], #[4, 8], #[5, 6, 7, 8], #[6, 8], #[7, 8], #[8], #[]
]

private def rows16 : Rows := #[
  #[],
  #[2, 12, 14, 16], #[3, 12, 15, 16], #[4, 8, 12, 16],
  #[5, 6, 7, 8, 13, 14, 15, 16], #[6, 8, 14, 16], #[7, 8, 15, 16], #[8, 16],
  #[9, 10, 11, 12, 13, 14, 15, 16], #[10, 12, 14, 16], #[11, 12, 15, 16], #[12, 16],
  #[13, 14, 15, 16], #[14, 16], #[15, 16], #[16], #[]
]

private def rows32 : Rows := #[
  #[],
  #[2, 12, 14, 16, 18, 28, 30, 32], #[3, 12, 15, 16, 19, 28, 31, 32],
  #[4, 8, 12, 16, 20, 24, 28, 32], #[5, 6, 7, 8, 13, 14, 15, 16, 21, 22, 23, 24, 29, 30, 31, 32],
  #[6, 24, 30, 32], #[7, 24, 31, 32], #[8, 16, 24, 32],
  #[9, 10, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28, 29, 30, 31, 32],
  #[10, 28, 30, 32], #[11, 28, 31, 32], #[12, 16, 28, 32],
  #[13, 14, 15, 16, 29, 30, 31, 32], #[14, 16, 30, 32], #[15, 16, 31, 32], #[16, 32],
  #[17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32],
  #[18, 28, 30, 32], #[19, 28, 31, 32], #[20, 24, 28, 32],
  #[21, 22, 23, 24, 29, 30, 31, 32], #[22, 24, 30, 32], #[23, 24, 31, 32], #[24, 32],
  #[25, 26, 27, 28, 29, 30, 31, 32], #[26, 28, 30, 32], #[27, 28, 31, 32], #[28, 32],
  #[29, 30, 31, 32], #[30, 32], #[31, 32], #[32], #[]
]

private theorem table4 : prefixesCheck 4 rows4 = true := by decide +kernel
private theorem table8 : prefixesCheck 8 rows8 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
private theorem table16 : prefixesCheck 16 rows16 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem table32 : prefixesCheck 32 rows32 = true := by decide +kernel

private theorem index_rightIter_one (H : Leveled) : index H (rightIter .gen 1) = 1 := by
  refine index_eq_of_residue H (rightIter .gen 1) 1 ?_ ?_
  · change value 2 1 1 = 2
    exact (value_source 2).first (by decide) (by decide)
  · change value 4 1 1 ≠ 4
    rw [(value_source 4).first (by decide) (by decide)]
    decide

private theorem index_rightIter_two (H : Leveled) : index H (rightIter .gen 2) = 2 := by
  refine index_eq_of_residue H (rightIter .gen 2) 2 ?_ ?_
  · change value 4 1 (value 4 1 1) = 4
    rw [(value_source 4).first (by decide) (by decide)]
    exact candidate_value table4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · change value 8 1 (value 8 1 1) ≠ 8
    rw [(value_source 8).first (by decide) (by decide),
        candidate_value (out := 4) table8 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
    decide

private theorem res16_r2 : residue 4 (rightIter .gen 2) = 12 := by
  change value 16 1 (value 16 1 1) = 12
  rw [(value_source 16).first (by decide) (by decide)]
  exact candidate_value table16 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem res32_r2 : residue 5 (rightIter .gen 2) = 12 := by
  change value 32 1 (value 32 1 1) = 12
  rw [(value_source 32).first (by decide) (by decide)]
  exact candidate_value table32 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem index_rightIter_three (H : Leveled) : index H (rightIter .gen 3) = 4 := by
  refine index_eq_of_residue H (rightIter .gen 3) 4 ?_ ?_
  · change value 16 1 (residue 4 (rightIter .gen 2)) = 16
    rw [res16_r2]
    exact candidate_value table16 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · change value 32 1 (residue 5 (rightIter .gen 2)) ≠ 32
    rw [res32_r2,
        candidate_value (out := 16) table32 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
    decide

private theorem four_le_index_lp4_r2 (H : Leveled) :
    4 ≤ index H (.app (leftPow .gen 4) (rightIter .gen 2)) := by
  apply (zero_iff H 4 _).mp
  change value 16 (residue 4 (leftPow .gen 4)) (residue 4 (rightIter .gen 2)) = 16
  rw [residue_leftPow_gen 4 4, res16_r2]
  exact candidate_value table16 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem index_lp6_r1 (H : Leveled) :
    index H (.app (leftPow .gen 6) (rightIter .gen 1)) = 4 := by
  refine index_eq_of_residue H (.app (leftPow .gen 6) (rightIter .gen 1)) 4 ?_ ?_
  · change value 16 (residue 4 (leftPow .gen 6)) (value 16 1 1) = 16
    rw [residue_leftPow_gen 4 6, (value_source 16).first (by decide) (by decide)]
    exact candidate_value table16 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · change value 32 (residue 5 (leftPow .gen 6)) (value 32 1 1) ≠ 32
    rw [residue_leftPow_gen 5 6, (value_source 32).first (by decide) (by decide),
        candidate_value (out := 16) table32 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
    decide

private theorem index_lp10_r0 (H : Leveled) :
    index H (.app (leftPow .gen 10) .gen) = 2 := by
  change index H (leftPow .gen 11) = 2
  refine index_eq_of_residue H (leftPow .gen 11) 2 ?_ ?_
  · rw [residue_leftPow_gen 2 11]; decide
  · rw [residue_leftPow_gen 3 11]; decide

private theorem index_lp12_r1 (H : Leveled) :
    index H (.app (leftPow .gen 12) (rightIter .gen 1)) = 4 := by
  refine index_eq_of_residue H (.app (leftPow .gen 12) (rightIter .gen 1)) 4 ?_ ?_
  · change value 16 (residue 4 (leftPow .gen 12)) (value 16 1 1) = 16
    rw [residue_leftPow_gen 4 12, (value_source 16).first (by decide) (by decide)]
    exact candidate_value table16 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · change value 32 (residue 5 (leftPow .gen 12)) (value 32 1 1) ≠ 32
    rw [residue_leftPow_gen 5 12, (value_source 32).first (by decide) (by decide),
        candidate_value (out := 16) table32 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
    decide

private theorem index_lp13_r1 (H : Leveled) :
    index H (.app (leftPow .gen 13) (rightIter .gen 1)) = 4 := by
  refine index_eq_of_residue H (.app (leftPow .gen 13) (rightIter .gen 1)) 4 ?_ ?_
  · change value 16 (residue 4 (leftPow .gen 13)) (value 16 1 1) = 16
    rw [residue_leftPow_gen 4 13, (value_source 16).first (by decide) (by decide)]
    exact candidate_value table16 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · change value 32 (residue 5 (leftPow .gen 13)) (value 32 1 1) ≠ 32
    rw [residue_leftPow_gen 5 13, (value_source 32).first (by decide) (by decide),
        candidate_value (out := 16) table32 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
    decide

private theorem index_lp13 (H : Leveled) :
    index H (leftPow .gen 13) = 1 := by
  refine index_eq_of_residue H (leftPow .gen 13) 1 ?_ ?_
  · rw [residue_leftPow_gen 1 13]; decide
  · rw [residue_leftPow_gen 2 13]; decide

end ResidueAndIndices

/-! ## Section 3. Sharp `κ`-Orbit Bounds for `m = 3, 4, 5, 6, 7` and All `m ≥ 7` -/

section SharpKappaBounds

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

theorem crit_lp_three (g : Self ho) : (Alg).crit (lp g 3) = kappa Alg g 2 :=
  crit_eval_leftPow_three Cmp g .gen

theorem act_lp_two_kappa_zero (g : Self ho) :
    (Alg).act (lp g 2) (kappa Alg g 0) = kappa Alg g 2 :=
  act_eval_leftPow_two_crit Cmp g .gen

/-- Sharp `m = 3` (`g_4`) `κ`-bound: `g_4(κ_k) ≤ κ_{k+1}` for all `k` (strict for `k ≤ 2`). -/
theorem act_lp_three_kappa_lt_of_le_two (g : Self ho) {k : ℕ} (hk : k ≤ 2) :
    (Alg).act (lp g 3) (kappa Alg g k) < kappa Alg g (k + 1) := by
  match k with
  | 0 =>
    have hfix : (Alg).act (lp g 3) (kappa Alg g 0) = kappa Alg g 0 :=
      (Alg).crit_fix (lp g 3) (kappa Alg g 0)
        (by rw [crit_lp_three]; exact kappa_strictMono g (by omega))
    rw [hfix]
    exact kappa_strictMono g (by omega)
  | 1 =>
    have hfix : (Alg).act (lp g 3) (kappa Alg g 1) = kappa Alg g 1 :=
      (Alg).crit_fix (lp g 3) (kappa Alg g 1)
        (by rw [crit_lp_three]; exact kappa_strictMono g (by omega))
    rw [hfix]
    exact kappa_strictMono g (by omega)
  | 2 =>
    have h1 : (Alg).act (lp g 3) (kappa Alg g 2) = (Alg).act (lp g 2) (kappa Alg g 1) := by
      conv_lhs => rw [← act_lp_two_kappa_zero g]
      exact act_lp_app_eq g 2 (kappa Alg g 0)
    rw [h1]
    calc (Alg).act (lp g 2) (kappa Alg g 1)
        < (Alg).act (lp g 2) (kappa Alg g 2) :=
          (Alg).act_strictMono (lp g 2) (kappa_strictMono g (by omega))
      _ = kappa Alg g 3 := act_lp_kappa_eq_of_ge g 2 2 le_rfl

/-- **Sharp `m = 4` (`g_5`) `κ`-Bound (pure algebra, zero Laver tables)**:
    `g_5(κ_k) < κ_{k+2}` for every `k : ℕ`. -/
theorem act_lp_four_kappa_lt (g : Self ho) (k : ℕ) :
    (Alg).act (lp g 4) (kappa Alg g k) < kappa Alg g (k + 2) := by
  match k with
  | 0 =>
    have hfix : (Alg).act (lp g 3) (kappa Alg g 0) = kappa Alg g 0 :=
      (Alg).crit_fix (lp g 3) (kappa Alg g 0)
        (by rw [crit_lp_three]; exact kappa_strictMono g (by omega))
    have h1 : (Alg).act (lp g 4) (kappa Alg g 0) = (Alg).act (lp g 3) (kappa Alg g 1) := by
      conv_lhs => rw [← hfix]
      exact act_lp_app_eq g 3 (kappa Alg g 0)
    rw [h1]
    exact act_lp_three_kappa_lt_of_le_two g (by omega)
  | 1 =>
    have hfix : (Alg).act (lp g 3) (kappa Alg g 1) = kappa Alg g 1 :=
      (Alg).crit_fix (lp g 3) (kappa Alg g 1)
        (by rw [crit_lp_three]; exact kappa_strictMono g (by omega))
    have h1 : (Alg).act (lp g 4) (kappa Alg g 1) = (Alg).act (lp g 3) (kappa Alg g 2) := by
      conv_lhs => rw [← hfix]
      exact act_lp_app_eq g 3 (kappa Alg g 1)
    rw [h1]
    exact act_lp_three_kappa_lt_of_le_two g (by omega)
  | 2 =>
    calc (Alg).act (lp g 4) (kappa Alg g 2)
        < (Alg).act (lp g 3) (kappa Alg g 3) :=
          act_lp_kappa_lt_step g 3 2 (by rw [crit_lp_three])
      _ = kappa Alg g 4 := act_lp_kappa_eq_of_ge g 3 3 le_rfl
  | 3 =>
    calc (Alg).act (lp g 4) (kappa Alg g 3)
        < (Alg).act (lp g 3) (kappa Alg g 4) :=
          act_lp_kappa_lt_step g 3 3 (by rw [crit_lp_three]; exact (kappa_strictMono g).monotone (by omega))
      _ = kappa Alg g 5 := act_lp_kappa_eq_of_ge g 3 4 (by omega)
  | k + 4 =>
    rw [act_lp_kappa_eq_of_ge g 4 (k + 4) (by omega)]
    exact kappa_strictMono g (by omega)

theorem act_lp_four_kappa_zero (g : Self ho) :
    (Alg).act (lp g 4) (kappa Alg g 0) = kappa Alg g 1 := by
  have hfix0 : (Alg).act (lp g 3) (kappa Alg g 0) = kappa Alg g 0 :=
    (Alg).crit_fix (lp g 3) (kappa Alg g 0)
      (by rw [crit_lp_three]; exact kappa_strictMono g (by omega))
  have hfix1 : (Alg).act (lp g 3) (kappa Alg g 1) = kappa Alg g 1 :=
    (Alg).crit_fix (lp g 3) (kappa Alg g 1)
      (by rw [crit_lp_three]; exact kappa_strictMono g (by omega))
  conv_lhs => rw [← hfix0]
  rw [act_lp_app_eq g 3 (kappa Alg g 0)]
  exact hfix1

theorem crit_lp_five (g : Self ho) : (Alg).crit (lp g 5) = kappa Alg g 1 := by
  change (Alg).crit ((Alg).app (lp g 4) g) = kappa Alg g 1
  rw [(Alg).crit_app]
  exact act_lp_four_kappa_zero g

theorem kappa_three_le_act_lp_four_kappa_two (g : Self ho) :
    kappa Alg g 3 ≤ (Alg).act (lp g 4) (kappa Alg g 2) := by
  have H := levelled g
  have L := universeLaws ho
  rw [← crit_rightIter_gen g 3, ← crit_rightIter_gen g 2, ← (Alg).crit_app]
  change (Alg).crit (RealizeQiSource.eval Cmp g (rightIter .gen 3)) ≤
      (Alg).crit (RealizeQiSource.eval Cmp g (.app (leftPow .gen 4) (rightIter .gen 2)))
  rw [RealizeQiUniversality.critical H g L (rightIter .gen 3),
      RealizeQiUniversality.critical H g L (.app (leftPow .gen 4) (rightIter .gen 2)),
      index_rightIter_three H]
  exact (RealizeAbstractTables.strict Alg g).monotone (four_le_index_lp4_r2 H)

/-- **Sharp `m = 5` (`g_6`) `κ`-Bound**: `g_6(κ_k) < κ_{k+2}` for every `k : ℕ`. -/
theorem act_lp_five_kappa_lt (g : Self ho) (k : ℕ) :
    (Alg).act (lp g 5) (kappa Alg g k) < kappa Alg g (k + 2) := by
  match k with
  | 0 =>
    have hfix : (Alg).act (lp g 5) (kappa Alg g 0) = kappa Alg g 0 :=
      (Alg).crit_fix (lp g 5) (kappa Alg g 0)
        (by rw [crit_lp_five]; exact kappa_strictMono g (by omega))
    rw [hfix]
    exact kappa_strictMono g (by omega)
  | 1 =>
    have h1 : (Alg).act (lp g 5) (kappa Alg g 1) = (Alg).act (lp g 4) (kappa Alg g 1) := by
      conv_lhs => rw [← act_lp_four_kappa_zero g]
      exact act_lp_app_eq g 4 (kappa Alg g 0)
    rw [h1]
    exact act_lp_four_kappa_lt g 1
  | 2 =>
    have hfix1 : (Alg).act (lp g 3) (kappa Alg g 1) = kappa Alg g 1 :=
      (Alg).crit_fix (lp g 3) (kappa Alg g 1)
        (by rw [crit_lp_three]; exact kappa_strictMono g (by omega))
    have h41 : (Alg).act (lp g 4) (kappa Alg g 1) = (Alg).act (lp g 3) (kappa Alg g 2) := by
      conv_lhs => rw [← hfix1]
      exact act_lp_app_eq g 3 (kappa Alg g 1)
    have hlt2 : kappa Alg g 2 < (Alg).act (lp g 4) (kappa Alg g 1) := by
      rw [h41]
      exact act_gt_self_of_crit_le (lp g 3) (by rw [crit_lp_three])
    calc (Alg).act (lp g 5) (kappa Alg g 2)
        < (Alg).act (lp g 5) ((Alg).act (lp g 4) (kappa Alg g 1)) :=
          (Alg).act_strictMono (lp g 5) hlt2
      _ = (Alg).act (lp g 4) (kappa Alg g 2) := act_lp_app_eq g 4 (kappa Alg g 1)
      _ < kappa Alg g 4 := act_lp_four_kappa_lt g 2
  | 3 =>
    calc (Alg).act (lp g 5) (kappa Alg g 3)
        ≤ (Alg).act (lp g 5) ((Alg).act (lp g 4) (kappa Alg g 2)) :=
          ((Alg).act_strictMono (lp g 5)).monotone (kappa_three_le_act_lp_four_kappa_two g)
      _ = (Alg).act (lp g 4) (kappa Alg g 3) := act_lp_app_eq g 4 (kappa Alg g 2)
      _ < kappa Alg g 5 := act_lp_four_kappa_lt g 3
  | 4 =>
    calc (Alg).act (lp g 5) (kappa Alg g 4)
        < (Alg).act (lp g 5) (kappa Alg g 5) :=
          (Alg).act_strictMono (lp g 5) (kappa_strictMono g (by omega))
      _ = kappa Alg g 6 := act_lp_kappa_eq_of_ge g 5 5 le_rfl
  | k + 5 =>
    rw [act_lp_kappa_eq_of_ge g 5 (k + 5) (by omega)]
    exact kappa_strictMono g (by omega)

/-- **Sharp `m = 6` (`g_7`) `κ`-Bound**: `g_7(κ_k) < κ_{k+3}` for every `k : ℕ`. -/
theorem act_lp_six_kappa_lt (g : Self ho) (k : ℕ) :
    (Alg).act (lp g 6) (kappa Alg g k) < kappa Alg g (k + 3) :=
  lt_of_le_of_lt (act_lp_kappa_le_step g 5 k) (act_lp_five_kappa_lt g (k + 1))

theorem act_lp_six_kappa_one_eq_kappa_three (g : Self ho) :
    (Alg).act (lp g 6) (kappa Alg g 1) = kappa Alg g 3 := by
  have H := levelled g
  have L := universeLaws ho
  rw [← crit_rightIter_gen g 1, ← (Alg).crit_app, ← crit_rightIter_gen g 3]
  change (Alg).crit (RealizeQiSource.eval Cmp g (.app (leftPow .gen 6) (rightIter .gen 1))) =
      (Alg).crit (RealizeQiSource.eval Cmp g (rightIter .gen 3))
  rw [RealizeQiUniversality.critical H g L (.app (leftPow .gen 6) (rightIter .gen 1)),
      RealizeQiUniversality.critical H g L (rightIter .gen 3),
      index_lp6_r1 H, index_rightIter_three H]

theorem kappa_two_lt_crit_lp_seven (g : Self ho) :
    kappa Alg g 2 < (Alg).crit (lp g 7) := by
  have H := levelled g
  have L := universeLaws ho
  rw [← crit_rightIter_gen g 2]
  change (Alg).crit (RealizeQiSource.eval Cmp g (rightIter .gen 2)) <
      (Alg).crit (RealizeQiSource.eval Cmp g (leftPow .gen 7))
  rw [RealizeQiUniversality.critical H g L (rightIter .gen 2),
      RealizeQiUniversality.critical H g L (leftPow .gen 7),
      index_rightIter_two H,
      show (7 : ℕ) = 2 ^ 3 - 1 by decide,
      index_leftPow_twoPow_sub_one H 3]
  exact RealizeAbstractTables.strict Alg g (by omega)

/-- **Sharp `m = 7` (`g_8`) `κ`-Bound**: `g_8(κ_k) < κ_{k+3}` for every `k : ℕ`. -/
theorem act_lp_seven_kappa_lt (g : Self ho) (k : ℕ) :
    (Alg).act (lp g 7) (kappa Alg g k) < kappa Alg g (k + 3) := by
  match k with
  | 0 =>
    have hfix : (Alg).act (lp g 7) (kappa Alg g 0) = kappa Alg g 0 :=
      (Alg).crit_fix (lp g 7) (kappa Alg g 0)
        ((kappa_strictMono g (by omega : 0 < 2)).trans (kappa_two_lt_crit_lp_seven g))
    rw [hfix]
    exact kappa_strictMono g (by omega)
  | 1 =>
    have hfix : (Alg).act (lp g 7) (kappa Alg g 1) = kappa Alg g 1 :=
      (Alg).crit_fix (lp g 7) (kappa Alg g 1)
        ((kappa_strictMono g (by omega : 1 < 2)).trans (kappa_two_lt_crit_lp_seven g))
    rw [hfix]
    exact kappa_strictMono g (by omega)
  | 2 =>
    have hfix : (Alg).act (lp g 7) (kappa Alg g 2) = kappa Alg g 2 :=
      (Alg).crit_fix (lp g 7) (kappa Alg g 2) (kappa_two_lt_crit_lp_seven g)
    rw [hfix]
    exact kappa_strictMono g (by omega)
  | 3 =>
    have h3 : (Alg).act (lp g 7) (kappa Alg g 3) = (Alg).act (lp g 6) (kappa Alg g 2) := by
      conv_lhs => rw [← act_lp_six_kappa_one_eq_kappa_three g]
      exact act_lp_app_eq g 6 (kappa Alg g 1)
    rw [h3]
    exact (act_lp_six_kappa_lt g 2).trans (kappa_strictMono g (by omega))
  | 4 =>
    calc (Alg).act (lp g 7) (kappa Alg g 4)
        ≤ (Alg).act (lp g 6) (kappa Alg g 5) := act_lp_kappa_le_step g 6 4
      _ < (Alg).act (lp g 5) (kappa Alg g 6) :=
          act_lp_kappa_lt_step g 5 5 (by rw [crit_lp_five]; exact (kappa_strictMono g).monotone (by omega))
      _ = kappa Alg g 7 := act_lp_kappa_eq_of_ge g 5 6 (by omega)
  | 5 =>
    calc (Alg).act (lp g 7) (kappa Alg g 5)
        ≤ (Alg).act (lp g 6) (kappa Alg g 6) := act_lp_kappa_le_step g 6 5
      _ = kappa Alg g 7 := act_lp_kappa_eq_of_ge g 6 6 le_rfl
      _ < kappa Alg g 8 := kappa_strictMono g (by omega)
  | 6 =>
    calc (Alg).act (lp g 7) (kappa Alg g 6)
        < (Alg).act (lp g 7) (kappa Alg g 7) :=
          (Alg).act_strictMono (lp g 7) (kappa_strictMono g (by omega))
      _ = kappa Alg g 8 := act_lp_kappa_eq_of_ge g 7 7 le_rfl
      _ < kappa Alg g 9 := kappa_strictMono g (by omega)
  | k + 7 =>
    rw [act_lp_kappa_eq_of_ge g 7 (k + 7) (by omega)]
    exact kappa_strictMono g (by omega)

/-- **Uniform `m ≥ 7` `κ`-Bound**: for all `m ≥ 7` and all `k : ℕ`,
    `g_{m+1}(κ_k) < κ_{k + (m - 4)}`. -/
theorem act_lp_ge_seven_kappa_lt (g : Self ho) :
    ∀ {m : ℕ}, 7 ≤ m → ∀ k : ℕ, (Alg).act (lp g m) (kappa Alg g k) < kappa Alg g (k + (m - 4))
  | 7, _, k => act_lp_seven_kappa_lt g k
  | m + 8, _, k => by
    have ih := act_lp_ge_seven_kappa_lt g (m := m + 7) (by omega) (k + 1)
    have hstep := act_lp_kappa_le_step g (m + 7) k
    have heq : k + 1 + (m + 7 - 4) = k + (m + 8 - 4) := by omega
    rw [heq] at ih
    exact lt_of_le_of_lt hstep ih

end SharpKappaBounds

/-! ## Section 4. Unconditional All-`n` `Fin 2` Invariance and Infinite Named-Coincidence Family -/

section Fin2Invariance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

/-- General bridge: if `r ≥ 1` and `lp g m < cp g r` on `[crit g, o)` in both movers,
    then `{leftPow w m, compPow w r}` is unconditionally `Fin 2`-invariant. -/
private theorem two_invariant_leftPow_vs_compPow_of_dom (z : Self ho) (z' : Self ho')
    (w : Code) (m r : ℕ) (hr : 1 ≤ r)
    (hdom : ∀ x : Set.Iio o, (Alg).crit (RealizeQiSource.eval Cmp z w) ≤ x →
      (Alg).act (lp (RealizeQiSource.eval Cmp z w) m) x <
        (Alg).act (cp (RealizeQiSource.eval Cmp z w) r) x)
    (hdom' : ∀ x' : Set.Iio o', (Alg').crit (RealizeQiSource.eval Cmp' z' w) ≤ x' →
      (Alg').act (lp (RealizeQiSource.eval Cmp' z' w) m) x' <
        (Alg').act (cp (RealizeQiSource.eval Cmp' z' w) r) x')
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w m, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w m, compPow w r} : Set Code) P := by
  have hlp : substCode w (leftPow .gen m) = leftPow w m := substCode_leftPow w m
  have hcp : substCode w (compPow .gen r) = compPow w r := by rw [substCode_compPow]; rfl
  have hshift_ne : codeShift (leftPow .gen m) ≠ codeShift (compPow .gen r) := by
    simp [codeShift_leftPow, codeShift_compPow, codeShift]; omega
  have hsep : (Alg).crit (RealizeQiSource.eval Cmp z (leftPow w m)) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (compPow w r)) ∨
      RealizeQiSource.eval Cmp z (leftPow w m) = RealizeQiSource.eval Cmp z (compPow w r) ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (leftPow w m)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (compPow w r)) (γ z k) := by
    rw [← hlp, ← hcp]
    exact Or.inr (Or.inr (pairSep_of_codeShift_ne_base z w hshift_ne))
  refine (two_invariant_pair_iff_coinc z z' (leftPow w m) (compPow w r) hsep).mpr ?_ P
  refine iff_of_false ?_ ?_
  · rintro ⟨x, hx, heq⟩
    have hx' : (Alg).crit (RealizeQiSource.eval Cmp z w) ≤ x := by
      have h1 := le_trans (le_max_right _ _) hx
      rwa [eval_compPow_eq_cp, crit_cp] at h1
    rw [eval_leftPow_eq_lp, eval_compPow_eq_cp] at heq
    exact (ne_of_lt (hdom x hx')) heq
  · rintro ⟨x', hx', heq'⟩
    have hx'' : (Alg').crit (RealizeQiSource.eval Cmp' z' w) ≤ x' := by
      have h1 := le_trans (le_max_right _ _) hx'
      rwa [eval_compPow_eq_cp, crit_cp] at h1
    rw [eval_leftPow_eq_lp, eval_compPow_eq_cp] at heq'
    exact (ne_of_lt (hdom' x' hx'')) heq'

/-- **Main Theorem 1 (`m = 4`, all `r ≥ 2`)**:
    `{leftPow w 4, compPow w r}` (`{g_5, g^{r+1}}`) is unconditionally `Fin 2`-invariant
    for every `r ≥ 2` (pure algebra, zero Laver tables). -/
theorem two_invariant_leftPow_four_vs_compPow_of_two_le (z : Self ho) (z' : Self ho')
    (w : Code) (r : ℕ) (hr : 2 ≤ r) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w 4, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w 4, compPow w r} : Set Code) P :=
  two_invariant_leftPow_vs_compPow_of_dom z z' w 4 r (by omega)
    (fun _ hx => act_lp_lt_cp_of_kappa_lt _ 4 2 r hr (act_lp_four_kappa_lt _) hx)
    (fun _ hx => act_lp_lt_cp_of_kappa_lt _ 4 2 r hr (act_lp_four_kappa_lt _) hx) P

/-- **Main Theorem 2 (`m = 5`, all `r ≥ 2`)**:
    `{leftPow w 5, compPow w r}` (`{g_6, g^{r+1}}`) is unconditionally `Fin 2`-invariant
    for every `r ≥ 2`. -/
theorem two_invariant_leftPow_five_vs_compPow_of_two_le (z : Self ho) (z' : Self ho')
    (w : Code) (r : ℕ) (hr : 2 ≤ r) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w 5, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w 5, compPow w r} : Set Code) P :=
  two_invariant_leftPow_vs_compPow_of_dom z z' w 5 r (by omega)
    (fun _ hx => act_lp_lt_cp_of_kappa_lt _ 5 2 r hr (act_lp_five_kappa_lt _) hx)
    (fun _ hx => act_lp_lt_cp_of_kappa_lt _ 5 2 r hr (act_lp_five_kappa_lt _) hx) P

/-- **Main Theorem 3 (`m = 6`, all `r ≥ 3`)**:
    `{leftPow w 6, compPow w r}` (`{g_7, g^{r+1}}`) is unconditionally `Fin 2`-invariant
    for every `r ≥ 3`. -/
theorem two_invariant_leftPow_six_vs_compPow_of_three_le (z : Self ho) (z' : Self ho')
    (w : Code) (r : ℕ) (hr : 3 ≤ r) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w 6, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w 6, compPow w r} : Set Code) P :=
  two_invariant_leftPow_vs_compPow_of_dom z z' w 6 r (by omega)
    (fun _ hx => act_lp_lt_cp_of_kappa_lt _ 6 3 r hr (act_lp_six_kappa_lt _) hx)
    (fun _ hx => act_lp_lt_cp_of_kappa_lt _ 6 3 r hr (act_lp_six_kappa_lt _) hx) P

/-- **Main Theorem 4 (Uniform All-`m ≥ 7` Improvement: `r ≥ m - 4`)**:
    for all `m ≥ 7` and all `r ≥ m - 4`, `{leftPow w m, compPow w r}` is unconditionally
    `Fin 2`-invariant across all limit ranks, strong movers, and codes `w`. -/
theorem two_invariant_leftPow_vs_compPow_of_sub_four_le (z : Self ho) (z' : Self ho')
    (w : Code) (m r : ℕ) (hm : 7 ≤ m) (hmr : m - 4 ≤ r) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w m, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w m, compPow w r} : Set Code) P :=
  two_invariant_leftPow_vs_compPow_of_dom z z' w m r (by omega)
    (fun _ hx => act_lp_lt_cp_of_kappa_lt _ m (m - 4) r hmr (act_lp_ge_seven_kappa_lt _ hm) hx)
    (fun _ hx => act_lp_lt_cp_of_kappa_lt _ m (m - 4) r hmr (act_lp_ge_seven_kappa_lt _ hm) hx) P

/-- **Main Theorem 5 (Universal Infinite Named-Coincidence Family)**:
    for every `r : ℕ`, with `j = index (rightIter .gen (r + 1))`,
    `leftPow w (2 ^ j - 2)` and `compPow w r` coincide at `crit (eval w)` (`κ_0`),
    yielding unconditional all-`n` `Fin 2` invariance for `{leftPow w (2 ^ j - 2), compPow w r}`. -/
theorem two_invariant_leftPow_twoPow_sub_two_vs_compPow (z : Self ho) (z' : Self ho')
    (w : Code) (r : ℕ) (P : Pattern (Fin 2)) :
    let j := RealizeQiComparison.index (levelled z) (rightIter .gen (r + 1))
    Observes Cmp z ({leftPow w (2 ^ j - 2), compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w (2 ^ j - 2), compPow w r} : Set Code) P := by
  dsimp only
  have H := levelled z
  have L := universeLaws ho
  let g : Self ho := RealizeQiSource.eval Cmp z w
  cases r with
  | zero =>
    have hj1 : RealizeQiComparison.index (levelled z) (rightIter .gen 1) = 1 :=
      index_rightIter_one H
    rw [hj1]
    have hset : ({leftPow w (2 ^ 1 - 2), compPow w 0} : Set Code) = ({w} : Set Code) := by
      simp [leftPow, compPow]
    rw [hset]
    exact two_invariant_singleton z z' w P
  | succ r =>
    set j := RealizeQiComparison.index (levelled z) (rightIter .gen (r + 1 + 1))
    have hj_pos : 1 ≤ j := by
      have hlt : kappa Alg g 0 < kappa Alg g (r + 1 + 1) := kappa_strictMono g (Nat.succ_pos _)
      rw [← crit_rightIter_gen g 0, ← crit_rightIter_gen g (r + 1 + 1),
          RealizeQiUniversality.critical H g L (rightIter .gen 0),
          RealizeQiUniversality.critical H g L (rightIter .gen (r + 1 + 1)),
          (RealizeAbstractTables.strict Alg g).lt_iff_lt] at hlt
      have h0 : RealizeQiComparison.index H (rightIter .gen 0) = 0 := index_gen H
      change RealizeQiComparison.index H (rightIter .gen 0) < j at hlt
      omega
    have h2_le : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj_pos
    have hlp : substCode w (leftPow .gen (2 ^ j - 2)) = leftPow w (2 ^ j - 2) :=
      substCode_leftPow w (2 ^ j - 2)
    have hcp : substCode w (compPow .gen (r + 1)) = compPow w (r + 1) := by
      rw [substCode_compPow]; rfl
    rw [← hlp, ← hcp]
    refine two_invariant_of_named_coinc_of_codeShift_ne_base z z' w
      (by simp [codeShift_leftPow, codeShift_compPow, codeShift])
      (RealizeQiComparison.index H w) ?_ ?_ P
    · rw [hlp, hcp, eval_leftPow_eq_lp, eval_compPow_eq_cp, crit_cp,
          ← RealizeQiUniversality.critical H z L w]
      have heven : Even (2 ^ j - 2) := by
        obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [hj']
        refine ⟨2 ^ j' - 1, ?_⟩
        have h1 : 1 ≤ 2 ^ j' := Nat.one_le_two_pow
        have h2 : 2 ^ (j' + 1) = 2 ^ j' + 2 ^ j' := by rw [pow_succ, mul_two]
        omega
      have hcrit_lp : (Alg).crit (lp g (2 ^ j - 2)) = (Alg).crit g := by
        change (Alg).crit (RealizeQiSource.eval Cmp g (leftPow .gen (2 ^ j - 2))) =
          (Alg).crit (RealizeQiSource.eval Cmp g .gen)
        rw [RealizeQiUniversality.critical H g L (leftPow .gen (2 ^ j - 2)),
            RealizeQiUniversality.critical H g L .gen,
            index_leftPow_even H heven, index_gen H]
      change max ((Alg).crit (lp g (2 ^ j - 2))) ((Alg).crit g) ≤ (Alg).crit g
      rw [hcrit_lp, max_self]
    · rw [hlp, hcp, eval_leftPow_eq_lp, eval_compPow_eq_cp,
          ← RealizeQiUniversality.critical H z L w]
      change (Alg).act (lp g (2 ^ j - 2)) ((Alg).crit g) = (Alg).act (cp g (r + 1)) (kappa Alg g 0)
      rw [act_cp_kappa, zero_add, ← (Alg).crit_app]
      have hsucc : (Alg).app (lp g (2 ^ j - 2)) g = lp g (2 ^ j - 1) := by
        have h1 : (2 ^ j - 2) + 1 = 2 ^ j - 1 := by omega
        rw [← lp_succ, h1]
      rw [hsucc, ← crit_rightIter_gen g (r + 1 + 1)]
      change (Alg).crit (RealizeQiSource.eval Cmp g (leftPow .gen (2 ^ j - 1))) =
        (Alg).crit (RealizeQiSource.eval Cmp g (rightIter .gen (r + 1 + 1)))
      rw [RealizeQiUniversality.critical H g L (leftPow .gen (2 ^ j - 1)),
          RealizeQiUniversality.critical H g L (rightIter .gen (r + 1 + 1)),
          index_leftPow_twoPow_sub_one H j]

/-- **Corollary 5a (`m = 14, r = 2`)**: `{leftPow w 14, compPow w 2}` (`{g_{15}, g^3}`)
    coincides at `crit (eval w)` and is unconditionally `Fin 2`-invariant for all `w`. -/
theorem two_invariant_leftPow_fourteen_vs_compPow_two (z : Self ho) (z' : Self ho')
    (w : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w 14, compPow w 2} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w 14, compPow w 2} : Set Code) P := by
  have h := two_invariant_leftPow_twoPow_sub_two_vs_compPow z z' w 2 P
  dsimp only at h
  rw [index_rightIter_three (levelled z)] at h
  exact h

/-- **Main Theorem 6 (Concrete `r = 1` Named Coincidences for `m ∈ {6, 10, 12, 13}`)**:
    `{leftPow w m, compPow w 1}` (`{g_{m+1}, g^2}`) coincides at `κ_1` (for `m ∈ {6, 12, 13}`)
    or `κ_0` (for `m = 10`), yielding unconditional all-`n` `Fin 2` invariance. -/
theorem two_invariant_leftPow_six_vs_compPow_one (z : Self ho) (z' : Self ho')
    (w : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w 6, compPow w 1} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w 6, compPow w 1} : Set Code) P := by
  have H := levelled z
  have L := universeLaws ho
  let g : Self ho := RealizeQiSource.eval Cmp z w
  have hlp : substCode w (leftPow .gen 6) = leftPow w 6 := substCode_leftPow w 6
  have hcp : substCode w (compPow .gen 1) = compPow w 1 := by rw [substCode_compPow]; rfl
  rw [← hlp, ← hcp]
  refine two_invariant_of_named_coinc_of_codeShift_ne_base z z' w
    (by simp [codeShift_leftPow, codeShift_compPow, codeShift])
    (RealizeQiComparison.index H (rightIter w 1)) ?_ ?_ P
  · rw [hlp, hcp, eval_leftPow_eq_lp, eval_compPow_eq_cp, crit_cp,
        ← RealizeQiUniversality.critical H z L (rightIter w 1),
        crit_eval_rightIter Cmp z w 1]
    have hcrit6 : (Alg).crit (lp g 6) = (Alg).crit g := by
      change (Alg).crit (RealizeQiSource.eval Cmp g (leftPow .gen 6)) =
        (Alg).crit (RealizeQiSource.eval Cmp g .gen)
      rw [RealizeQiUniversality.critical H g L (leftPow .gen 6),
          RealizeQiUniversality.critical H g L .gen,
          index_leftPow_even H ⟨3, rfl⟩, index_gen H]
    change max ((Alg).crit (lp g 6)) ((Alg).crit g) ≤ kappa Alg g 1
    rw [hcrit6, max_self]
    exact (kappa_strictMono g).monotone (by omega : 0 ≤ 1)
  · rw [hlp, hcp, eval_leftPow_eq_lp, eval_compPow_eq_cp,
        ← RealizeQiUniversality.critical H z L (rightIter w 1),
        crit_eval_rightIter Cmp z w 1]
    change (Alg).act (lp g 6) (kappa Alg g 1) = (Alg).act (cp g 1) (kappa Alg g 1)
    rw [act_cp_kappa, act_lp_six_kappa_one_eq_kappa_three g]

theorem two_invariant_leftPow_ten_vs_compPow_one (z : Self ho) (z' : Self ho')
    (w : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w 10, compPow w 1} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w 10, compPow w 1} : Set Code) P := by
  have H := levelled z
  have L := universeLaws ho
  let g : Self ho := RealizeQiSource.eval Cmp z w
  have hlp : substCode w (leftPow .gen 10) = leftPow w 10 := substCode_leftPow w 10
  have hcp : substCode w (compPow .gen 1) = compPow w 1 := by rw [substCode_compPow]; rfl
  rw [← hlp, ← hcp]
  refine two_invariant_of_named_coinc_of_codeShift_ne_base z z' w
    (by simp [codeShift_leftPow, codeShift_compPow, codeShift])
    (RealizeQiComparison.index H w) ?_ ?_ P
  · rw [hlp, hcp, eval_leftPow_eq_lp, eval_compPow_eq_cp, crit_cp,
        ← RealizeQiUniversality.critical H z L w]
    have hcrit10 : (Alg).crit (lp g 10) = (Alg).crit g := by
      change (Alg).crit (RealizeQiSource.eval Cmp g (leftPow .gen 10)) =
        (Alg).crit (RealizeQiSource.eval Cmp g .gen)
      rw [RealizeQiUniversality.critical H g L (leftPow .gen 10),
          RealizeQiUniversality.critical H g L .gen,
          index_leftPow_even H ⟨5, rfl⟩, index_gen H]
    change max ((Alg).crit (lp g 10)) ((Alg).crit g) ≤ (Alg).crit g
    rw [hcrit10, max_self]
  · rw [hlp, hcp, eval_leftPow_eq_lp, eval_compPow_eq_cp,
        ← RealizeQiUniversality.critical H z L w]
    change (Alg).act (lp g 10) ((Alg).crit g) = (Alg).act (cp g 1) (kappa Alg g 0)
    rw [act_cp_kappa, zero_add, ← (Alg).crit_app, ← crit_rightIter_gen g 2]
    change (Alg).crit (RealizeQiSource.eval Cmp g (.app (leftPow .gen 10) .gen)) =
      (Alg).crit (RealizeQiSource.eval Cmp g (rightIter .gen 2))
    rw [RealizeQiUniversality.critical H g L (.app (leftPow .gen 10) .gen),
        RealizeQiUniversality.critical H g L (rightIter .gen 2),
        index_lp10_r0 H, index_rightIter_two H]

theorem two_invariant_leftPow_twelve_vs_compPow_one (z : Self ho) (z' : Self ho')
    (w : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w 12, compPow w 1} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w 12, compPow w 1} : Set Code) P := by
  have H := levelled z
  have L := universeLaws ho
  let g : Self ho := RealizeQiSource.eval Cmp z w
  have hlp : substCode w (leftPow .gen 12) = leftPow w 12 := substCode_leftPow w 12
  have hcp : substCode w (compPow .gen 1) = compPow w 1 := by rw [substCode_compPow]; rfl
  rw [← hlp, ← hcp]
  refine two_invariant_of_named_coinc_of_codeShift_ne_base z z' w
    (by simp [codeShift_leftPow, codeShift_compPow, codeShift])
    (RealizeQiComparison.index H (rightIter w 1)) ?_ ?_ P
  · rw [hlp, hcp, eval_leftPow_eq_lp, eval_compPow_eq_cp, crit_cp,
        ← RealizeQiUniversality.critical H z L (rightIter w 1),
        crit_eval_rightIter Cmp z w 1]
    have hcrit12 : (Alg).crit (lp g 12) = (Alg).crit g := by
      change (Alg).crit (RealizeQiSource.eval Cmp g (leftPow .gen 12)) =
        (Alg).crit (RealizeQiSource.eval Cmp g .gen)
      rw [RealizeQiUniversality.critical H g L (leftPow .gen 12),
          RealizeQiUniversality.critical H g L .gen,
          index_leftPow_even H ⟨6, rfl⟩, index_gen H]
    change max ((Alg).crit (lp g 12)) ((Alg).crit g) ≤ kappa Alg g 1
    rw [hcrit12, max_self]
    exact (kappa_strictMono g).monotone (by omega : 0 ≤ 1)
  · rw [hlp, hcp, eval_leftPow_eq_lp, eval_compPow_eq_cp,
        ← RealizeQiUniversality.critical H z L (rightIter w 1),
        crit_eval_rightIter Cmp z w 1]
    change (Alg).act (lp g 12) (kappa Alg g 1) = (Alg).act (cp g 1) (kappa Alg g 1)
    rw [act_cp_kappa, ← crit_rightIter_gen g 1, ← (Alg).crit_app, ← crit_rightIter_gen g 3]
    change (Alg).crit (RealizeQiSource.eval Cmp g (.app (leftPow .gen 12) (rightIter .gen 1))) =
      (Alg).crit (RealizeQiSource.eval Cmp g (rightIter .gen 3))
    rw [RealizeQiUniversality.critical H g L (.app (leftPow .gen 12) (rightIter .gen 1)),
        RealizeQiUniversality.critical H g L (rightIter .gen 3),
        index_lp12_r1 H, index_rightIter_three H]

theorem two_invariant_leftPow_thirteen_vs_compPow_one (z : Self ho) (z' : Self ho')
    (w : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w 13, compPow w 1} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w 13, compPow w 1} : Set Code) P := by
  have H := levelled z
  have L := universeLaws ho
  let g : Self ho := RealizeQiSource.eval Cmp z w
  have hlp : substCode w (leftPow .gen 13) = leftPow w 13 := substCode_leftPow w 13
  have hcp : substCode w (compPow .gen 1) = compPow w 1 := by rw [substCode_compPow]; rfl
  rw [← hlp, ← hcp]
  refine two_invariant_of_named_coinc_of_codeShift_ne_base z z' w
    (by simp [codeShift_leftPow, codeShift_compPow, codeShift])
    (RealizeQiComparison.index H (rightIter w 1)) ?_ ?_ P
  · rw [hlp, hcp, eval_leftPow_eq_lp, eval_compPow_eq_cp, crit_cp,
        ← RealizeQiUniversality.critical H z L (rightIter w 1),
        crit_eval_rightIter Cmp z w 1]
    have hcrit13 : (Alg).crit (lp g 13) = kappa Alg g 1 := by
      rw [← crit_rightIter_gen g 1]
      change (Alg).crit (RealizeQiSource.eval Cmp g (leftPow .gen 13)) =
        (Alg).crit (RealizeQiSource.eval Cmp g (rightIter .gen 1))
      rw [RealizeQiUniversality.critical H g L (leftPow .gen 13),
          RealizeQiUniversality.critical H g L (rightIter .gen 1),
          index_lp13 H, index_rightIter_one H]
    change max ((Alg).crit (lp g 13)) ((Alg).crit g) ≤ kappa Alg g 1
    rw [hcrit13]
    exact max_le le_rfl ((kappa_strictMono g).monotone (by omega : 0 ≤ 1))
  · rw [hlp, hcp, eval_leftPow_eq_lp, eval_compPow_eq_cp,
        ← RealizeQiUniversality.critical H z L (rightIter w 1),
        crit_eval_rightIter Cmp z w 1]
    change (Alg).act (lp g 13) (kappa Alg g 1) = (Alg).act (cp g 1) (kappa Alg g 1)
    rw [act_cp_kappa, ← crit_rightIter_gen g 1, ← (Alg).crit_app, ← crit_rightIter_gen g 3]
    change (Alg).crit (RealizeQiSource.eval Cmp g (.app (leftPow .gen 13) (rightIter .gen 1))) =
      (Alg).crit (RealizeQiSource.eval Cmp g (rightIter .gen 3))
    rw [RealizeQiUniversality.critical H g L (.app (leftPow .gen 13) (rightIter .gen 1)),
        RealizeQiUniversality.critical H g L (rightIter .gen 3),
        index_lp13_r1 H, index_rightIter_three H]

end Fin2Invariance

/-! ## Section 5. Axiom Audit -/

#print axioms act_lp_kappa_le_step
#print axioms act_lp_lt_cp_of_kappa_lt
#print axioms index_leftPow_twoPow_sub_one
#print axioms act_lp_four_kappa_lt
#print axioms act_lp_five_kappa_lt
#print axioms act_lp_six_kappa_lt
#print axioms act_lp_seven_kappa_lt
#print axioms act_lp_ge_seven_kappa_lt
#print axioms two_invariant_leftPow_four_vs_compPow_of_two_le
#print axioms two_invariant_leftPow_five_vs_compPow_of_two_le
#print axioms two_invariant_leftPow_six_vs_compPow_of_three_le
#print axioms two_invariant_leftPow_vs_compPow_of_sub_four_le
#print axioms two_invariant_leftPow_twoPow_sub_two_vs_compPow
#print axioms two_invariant_leftPow_fourteen_vs_compPow_two
#print axioms two_invariant_leftPow_six_vs_compPow_one
#print axioms two_invariant_leftPow_ten_vs_compPow_one
#print axioms two_invariant_leftPow_twelve_vs_compPow_one
#print axioms two_invariant_leftPow_thirteen_vs_compPow_one

end LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds
