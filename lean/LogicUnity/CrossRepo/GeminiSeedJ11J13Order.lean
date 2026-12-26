import LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14

/-!
# MIXED-MINIMA (Row 11): Strict Ordering `j_(11)(4) < j_(13)(256) < j_(14)(256)`

Proves in finite Laver tables (without `I3`) and under `Leveled`:
1. `gen_four_gt_256`: at every height `N ≥ 257` with `actN N .gen 4 < N`, we have
   `256 < actN N (W 6) 2 < actN N (W 5) 2 < actN N .gen 4`.
   The proof uses only `succ_act`, `succ_sig`, `generator_small`, `actN_fix`,
   `actN_mono`, `actN_strict_active`, and `RoadStem256.left_powers.1` (`W 7 (2) = 256`).
2. `actN_W13_256_eq_W12_gen4` and `actN_W14_256_eq_W13_gen4`: exact finite-table identities
   at every height `N ≥ 257`.
3. `finite_j11_4_lt_j13_256` and `finite_j13_256_lt_j14_256`: unconditional finite-table
   strict inequalities when the relevant image lies below `N`.
4. Under `Leveled`:
   - `gen_four_gt_256_H : 256 < actH H .gen 4`
   - `j14At256 H := actH H (W 14) 256`
   - `named_order_chain : j11At4 H < j13At256 H ∧ j13At256 H < j14At256 H`
   - Direction (a remark, no theorem; header corrected when filed, N:integrate-gemini-12): since `j11At4 H < j13At256 H`,
     `j13At256 H < w` implies `j11At4 H < w`.

**Honest scope:** Does NOT prove `j13At16 H < j11At4 H`, does NOT determine `v` or `w`,
and does NOT decide `∃ ys, Least BOGainLimit.gainLimit ys`.
-/

namespace LogicUnity.CrossRepo.GeminiSeedJ11J13Order

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits
open RoadStem256 RealizeTapePointwise GeminiMixedSeedPlaces GeminiMixedSeedUpperJ13J14
open AppDyadicCritical (Leveled)

private theorem lift_act257' {N u v : ℕ} {w : LTerm} (hN : 257 ≤ N)
    (h : actN 257 w u = v) (hv : v < 257) : actN N w u = v := by
  rw [actN_project hN] at h
  omega

/-- At every height `N ≥ 257`, `actN N (W 7) 2 = 256`. -/
theorem actN_W7_2_eq_256 {N : ℕ} (hN : 257 ≤ N) :
    actN N (W 7) 2 = 256 :=
  lift_act257' hN RoadStem256.left_powers.1 (by decide)

/-- Helper: `actN N (W 1) u = actN N .gen u` by definition of `W 1 = shiftWord 0`. -/
private theorem W1_eq_gen : W 1 = .gen := rfl

/-- At every height `N ≥ 257` with `actN N .gen 4 < N`, we have the exact values
    on `W 2 .. W 6` and the strict chain
    `256 < actN N (W 6) 2 < actN N (W 5) 2 < actN N .gen 4`. -/
theorem gen_four_chain {N : ℕ} (hN : 257 ≤ N) (hcap : actN N .gen 4 < N) :
    256 < actN N (W 6) 2 ∧
      actN N (W 6) 2 < actN N (W 5) 2 ∧
      actN N (W 5) 2 < actN N .gen 4 := by
  obtain ⟨cg, g0, g1, g2, _⟩ := generator_small (N := N) (by omega)
  -- W 2: sig = 1, 0 ↦ 0, 1 ↦ 2, 2 ↦ 4, 4 ↦ j(4)
  have s2 : sigN N (W 2) = 1 := by
    have h := succ_sig (N := N) (n := 1) (by decide)
    rw [W1_eq_gen, cg, g0] at h
    exact h
  have w2_0 : actN N (W 2) 0 = 0 := actN_fix (by rw [s2]; decide)
  have w2_1 : actN N (W 2) 1 = 2 := by
    have h := succ_act (N := N) (n := 1) (by decide) 0
    rw [W1_eq_gen, g0, g1] at h
    exact h
  have w2_2 : actN N (W 2) 2 = 4 := by
    have h := succ_act (N := N) (n := 1) (by decide) 1
    rw [W1_eq_gen, g1, g2] at h
    exact h
  have w2_4 : actN N (W 2) 4 = actN N .gen 4 := by
    have h := succ_act (N := N) (n := 1) (by decide) 2
    rw [W1_eq_gen, g2] at h
    exact h
  -- W 3: sig = 0, 0 ↦ 2, 1 ↦ 3, 2 ↦ 4, 4 ↦ j(4)
  have w3_0 : actN N (W 3) 0 = 2 := by
    have h := succ_act (N := N) (n := 2) (by decide) 0
    rw [w2_0, g0, w2_1] at h
    exact h
  have w3_2 : actN N (W 3) 2 = 4 := by
    have h := succ_act (N := N) (n := 2) (by decide) 1
    rw [w2_1, g1, w2_2] at h
    exact h
  have w3_4 : actN N (W 3) 4 = actN N .gen 4 := by
    have h := succ_act (N := N) (n := 2) (by decide) 2
    rw [w2_2, g2, w2_4] at h
    exact h
  have w3_1 : actN N (W 3) 1 = 3 := by
    have hlt1 : actN N (W 3) 0 < actN N (W 3) 1 :=
      actN_strict_active (by decide) (by rw [w3_0]; omega)
    have hlt2 : actN N (W 3) 1 < actN N (W 3) 2 := by
      have h1N : actN N (W 3) 1 < N := by
        have hm := actN_mono N (W 3) (by decide : 1 ≤ 2)
        rw [w3_2] at hm
        omega
      exact actN_strict_active (by decide) h1N
    rw [w3_0] at hlt1
    rw [w3_2] at hlt2
    omega
  -- W 4: sig = 2, 0 ↦ 0, 1 ↦ 1, 2 ↦ 3, 3 ↦ 4, 4 ↦ j(4)
  have s4 : sigN N (W 4) = 2 := by
    have h := succ_sig (N := N) (n := 3) (by decide)
    rw [cg, w3_0] at h
    exact h
  have w4_0 : actN N (W 4) 0 = 0 := actN_fix (by rw [s4]; decide)
  have w4_1 : actN N (W 4) 1 = 1 := actN_fix (by rw [s4]; decide)
  have w4_2 : actN N (W 4) 2 = 3 := by
    have h := succ_act (N := N) (n := 3) (by decide) 0
    rw [w3_0, g0, w3_1] at h
    exact h
  have w4_3 : actN N (W 4) 3 = 4 := by
    have h := succ_act (N := N) (n := 3) (by decide) 1
    rw [w3_1, g1, w3_2] at h
    exact h
  have w4_4 : actN N (W 4) 4 = actN N .gen 4 := by
    have h := succ_act (N := N) (n := 3) (by decide) 2
    rw [w3_2, g2, w3_4] at h
    exact h
  -- W 5: 0 ↦ 1, 1 ↦ 3, 3 ↦ j(4)
  have w5_0 : actN N (W 5) 0 = 1 := by
    have h := succ_act (N := N) (n := 4) (by decide) 0
    rw [w4_0, g0, w4_1] at h
    exact h
  have w5_1 : actN N (W 5) 1 = 3 := by
    have h := succ_act (N := N) (n := 4) (by decide) 1
    rw [w4_1, g1, w4_2] at h
    exact h
  have w5_3 : actN N (W 5) 3 = actN N .gen 4 := by
    have h := succ_act (N := N) (n := 4) (by decide) 2
    rw [w4_2, g2, w4_4] at h
    exact h
  -- W 6: 1 ↦ 3, 3 ↦ W 5 (2)
  have w6_1 : actN N (W 6) 1 = 3 := by
    have h := succ_act (N := N) (n := 5) (by decide) 0
    rw [w5_0, g0, w5_1] at h
    exact h
  have w6_3 : actN N (W 6) 3 = actN N (W 5) 2 := by
    have h := succ_act (N := N) (n := 5) (by decide) 1
    rw [w5_1, g1] at h
    exact h
  -- W 7: 2 ↦ 256, 3 ↦ W 6 (2)
  have w7_2 : actN N (W 7) 2 = 256 := actN_W7_2_eq_256 hN
  have w7_3 : actN N (W 7) 3 = actN N (W 6) 2 := by
    have h := succ_act (N := N) (n := 6) (by decide) 1
    rw [w6_1, g1] at h
    exact h
  -- Strict chain
  have h1 : 256 < actN N (W 6) 2 := by
    have hlt := actN_strict_active (N := N) (a := W 7) (by decide : 2 < 3) (by rw [w7_2]; omega)
    rw [w7_2, w7_3] at hlt
    exact hlt
  have h5_2_lt : actN N (W 5) 2 < actN N .gen 4 := by
    have h5_2_le : actN N (W 5) 2 ≤ actN N .gen 4 := by
      have hm := actN_mono N (W 5) (by decide : 2 ≤ 3)
      rwa [w5_3] at hm
    have hlt := actN_strict_active (N := N) (a := W 5) (by decide : 2 < 3) (lt_of_le_of_lt h5_2_le hcap)
    rwa [w5_3] at hlt
  have h2 : actN N (W 6) 2 < actN N (W 5) 2 := by
    have h6_2_le : actN N (W 6) 2 ≤ actN N (W 5) 2 := by
      have hm := actN_mono N (W 6) (by decide : 2 ≤ 3)
      rwa [w6_3] at hm
    have hlt := actN_strict_active (N := N) (a := W 6) (by decide : 2 < 3)
      (lt_trans (lt_of_le_of_lt h6_2_le h5_2_lt) hcap)
    rwa [w6_3] at hlt
  exact ⟨h1, h2, h5_2_lt⟩

/-- Unconditional finite-table bound: `256 < actN N .gen 4` whenever `257 ≤ N` and `actN N .gen 4 < N`. -/
theorem gen_four_gt_256 {N : ℕ} (hN : 257 ≤ N) (hcap : actN N .gen 4 < N) :
    256 < actN N .gen 4 := by
  obtain ⟨h1, h2, h3⟩ := gen_four_chain hN hcap
  omega

/-- Exact finite-table identity: at every height `N ≥ 257`, `j_(13)(256) = j_(12)(j(4))`. -/
theorem actN_W13_256_eq_W12_gen4 {N : ℕ} (hN : 257 ≤ N) :
    actN N (W 13) 256 = actN N (W 12) (actN N .gen 4) := by
  obtain ⟨_, _, c4⟩ := orbit12_of_ge hN
  have h := succ_act (N := N) (n := 12) (by decide) 4
  rwa [c4] at h

/-- Exact finite-table identity: at every height `N ≥ 257`, `j_(14)(256) = j_(13)(j(4))`. -/
theorem actN_W14_256_eq_W13_gen4 {N : ℕ} (hN : 257 ≤ N) :
    actN N (W 14) 256 = actN N (W 13) (actN N .gen 4) := by
  obtain ⟨_, _, _, _, c4⟩ := orbit13_of_ge hN
  have h := succ_act (N := N) (n := 13) (by decide) 4
  rwa [c4] at h

/-- Finite-table strict ordering: `j_(11)(4) < j_(13)(256)`. -/
theorem finite_j11_4_lt_j13_256 {N : ℕ} (hN : 257 ≤ N)
    (hgen : actN N .gen 4 < N) (h11 : actN N (W 11) 4 < N) :
    actN N (W 11) 4 < actN N (W 13) 256 := by
  have hg := gen_four_gt_256 hN hgen
  have e11 := actN_W12_256_eq_W11_4 hN
  have e13 := actN_W13_256_eq_W12_gen4 hN
  rw [← e11, e13]
  exact actN_strict_active hg (e11.symm ▸ h11)

/-- Finite-table strict ordering: `j_(13)(256) < j_(14)(256)`. -/
theorem finite_j13_256_lt_j14_256 {N : ℕ} (hN : 257 ≤ N)
    (hgen : actN N .gen 4 < N) (h13 : actN N (W 13) 256 < N) :
    actN N (W 13) 256 < actN N (W 14) 256 := by
  have hg := gen_four_gt_256 hN hgen
  rw [actN_W14_256_eq_W13_gen4 hN]
  exact actN_strict_active hg h13

/-! ## Section 2. Global Statements under `Leveled` -/

/-- The named value `j_(14)(256)` under `Leveled`. -/
noncomputable def j14At256 (H : Leveled) : ℕ := actH H (W 14) 256

/-- Under `Leveled`, `256 < j(4)` (with explicit intermediate witnesses `W 6 (2)` and `W 5 (2)`). -/
theorem gen_four_gt_256_H (H : Leveled) :
    256 < actH H (W 6) 2 ∧
      actH H (W 6) 2 < actH H (W 5) 2 ∧
      actH H (W 5) 2 < actH H .gen 4 := by
  let M := max (max (actH H (W 6) 2) (actH H (W 5) 2)) (actH H .gen 4)
  let N := max 257 (M + 1)
  have hN : 257 ≤ N := le_max_left _ _
  have hMN : M < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have h6 : actH H (W 6) 2 < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hMN
  have h5 : actH H (W 5) 2 < N := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hMN
  have hg : actH H .gen 4 < N := lt_of_le_of_lt (le_max_right _ _) hMN
  have e6 : actN N (W 6) 2 = actH H (W 6) 2 := actN_eq_actH H h6
  have e5 : actN N (W 5) 2 = actH H (W 5) 2 := actN_eq_actH H h5
  have eg : actN N .gen 4 = actH H .gen 4 := actN_eq_actH H hg
  have hc := gen_four_chain hN (eg.symm ▸ hg)
  rwa [e6, e5, eg] at hc

/-- Under `Leveled`, the named witnesses satisfy the strict ordering
    `j11At4 H < j13At256 H < j14At256 H`. -/
theorem named_order_chain (H : Leveled) :
    j11At4 H < j13At256 H ∧ j13At256 H < j14At256 H := by
  let M := max (max (actH H .gen 4) (j11At4 H)) (max (j13At256 H) (j14At256 H))
  let N := max 257 (M + 1)
  have hN : 257 ≤ N := le_max_left _ _
  have hMN : M < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hg : actH H .gen 4 < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hMN
  have h11 : j11At4 H < N := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hMN
  have h13 : j13At256 H < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hMN
  have h14 : j14At256 H < N := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hMN
  have eg : actN N .gen 4 = actH H .gen 4 := actN_eq_actH H hg
  have e11 : actN N (W 11) 4 = j11At4 H := actN_eq_actH H h11
  have e13 : actN N (W 13) 256 = j13At256 H := actN_eq_actH H h13
  have e14 : actN N (W 14) 256 = j14At256 H := actN_eq_actH H h14
  have hlt1 := finite_j11_4_lt_j13_256 hN (eg.symm ▸ hg) (e11.symm ▸ h11)
  have hlt2 := finite_j13_256_lt_j14_256 hN (eg.symm ▸ hg) (e13.symm ▸ h13)
  rw [e11, e13] at hlt1
  rw [e13, e14] at hlt2
  exact ⟨hlt1, hlt2⟩

/-- Direct corollary combining `named_witness_lower_bounds` and `named_order_chain`. -/
theorem j11_4_lt_j13_256 (H : Leveled) : j11At4 H < j13At256 H :=
  (named_order_chain H).1

/-- Both `j13At16 H` and `j11At4 H` lie strictly below `j13At256 H`, which lies strictly below `j14At256 H`. -/
theorem upper_witnesses_below_j13_256 (H : Leveled) :
    j13At16 H < j13At256 H ∧ j11At4 H < j13At256 H ∧ j13At256 H < j14At256 H :=
  ⟨(named_witness_lower_bounds H).2.1, (named_order_chain H).1, (named_order_chain H).2⟩

#print axioms gen_four_chain
#print axioms gen_four_gt_256
#print axioms actN_W13_256_eq_W12_gen4
#print axioms actN_W14_256_eq_W13_gen4
#print axioms finite_j11_4_lt_j13_256
#print axioms finite_j13_256_lt_j14_256
#print axioms gen_four_gt_256_H
#print axioms named_order_chain
#print axioms j11_4_lt_j13_256
#print axioms upper_witnesses_below_j13_256

end LogicUnity.CrossRepo.GeminiSeedJ11J13Order
