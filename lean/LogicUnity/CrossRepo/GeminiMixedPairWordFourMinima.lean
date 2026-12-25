import LogicUnity.CrossRepo.RoadStem256
import LogicUnity.CrossRepo.RealizeTapePointwiseTower

/-!
# Exact unconditional minima at indices 8 and 16 for words with `4 ↦ 2^(2^k)`

For every `k ≥ 2`, set `q = tower k = 2^(2^k)`. This module determines,
unconditionally (without `Leveled`), the exact action of `pairWord 4 q` at
indices `4, 8, 16` and proves that `2 * q` and `q * q` are the exact minima of
`actN M u 8` and `actN M u 16` over all words `u : LTerm` with
`sigN M u = 4` and `actN M u 4 = q`.

In particular, at `k = 3` (`q = 256`), for every height `M > 512`:
- `sigN M (pairWord 4 256) = 4`, `actN M (pairWord 4 256) 4 = 256`, and
  `actN M (pairWord 4 256) 8 = 512`, which is the exact minimum of `actN M u 8`
  over all `u` with `sigN M u = 4`, `actN M u 4 = 256`, `actN M u 8 < M`.
- For every `M > 65536`, `actN M (pairWord 4 256) 16 = 65536`, which is the
  exact minimum of `actN M u 16` over all such `u` with `actN M u 16 < M`.
- Consequently, `sigN M u = 4 ∧ actN M u 4 = 256` does NOT force
  `65536 ≤ actN M u 8`, and no `y` with `512 ≤ y ≤ actN M (pairWord 4 256) 8`
  satisfies `Returns y 4`, blocking `GeminiSeedTransport.no_least_of_returns`
  on `pairWord 4 256` (and on any word attaining the minimum at index 8).

The proof generalizes `RoadStem256.top_row` (`k = 2`, `q = 16`) to all `k ≥ 2`
by combining `Width.pair_square`, `RealizeTapePointwise.stretch` /
`stretch_step`, and `RoadStem256.chase` + `RoadStem256.row` +
`RoadStem256.prod_act`.
-/

namespace LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open AppFiniteSourceSupply RealizeTapePointwise RealizeTapePointwise.Width
open RoadStem256

/-! ## Section 1: Height transfer for `sigN` and `actN` -/

private theorem actN_transfer {N M x v : ℕ} {a : LTerm}
    (h : actN N a x = v) (hvN : v < N) (hvM : v < M) :
    actN M a x = v := by
  rcases le_total M N with hMN | hNM
  · rw [actN_project hMN, h, min_eq_right hvM.le]
  · have hproj : actN N a x = min N (actN M a x) := actN_project hNM a x
    rw [h] at hproj
    omega

private theorem sigN_transfer {N M c : ℕ} {a : LTerm}
    (h : sigN N a = c) (hcN : c < N) (hcM : c < M) :
    sigN M a = c := by
  rcases le_total M N with hMN | hNM
  · rw [sigN_project hMN, h, min_eq_right hcM.le]
  · have hproj : sigN N a = min N (sigN M a) := sigN_project hNM a
    rw [h] at hproj
    omega

/-! ## Section 2: Dyadic-power action of `pairWord 1 (tower k)` -/

private theorem pow_act_exact {N m : ℕ} {f : LTerm}
    (h0 : actN N f 0 = 0) (h1 : actN N f 1 = 2 ^ m)
    (hm : actN N f (2 ^ m) = 2 ^ m * 2 ^ m) (hN : 2 ^ m * 2 ^ m < N) :
    ∀ d j, j + d = m → actN N f (2 ^ j) = 2 ^ j * 2 ^ m := by
  intro d
  induction d with
  | zero =>
    intro j hj
    have hjm : j = m := by omega
    subst hjm
    exact hm
  | succ d ih =>
    intro j hj
    have hnext : actN N f (2 ^ (j + 1)) = 2 ^ (j + 1) * 2 ^ m := ih (j + 1) (by omega)
    have hle : 2 ^ (j + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt_next : actN N f (2 ^ (j + 1)) < N := by
      have : 2 ^ (j + 1) * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hle
      omega
    have hlt_j : actN N f (2 ^ j) < N :=
      (actN_mono N f (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))).trans_lt hlt_next
    have hlow := stretch (N := N) (f := f) (q := 2 ^ m) (n := j) (by omega) hlt_j
    have hup := stretch_step (N := N) (f := f) (n := j) hlt_next
    rw [h0, hnext, pow_succ, Nat.mul_right_comm] at hup
    rw [h0] at hlow
    omega

/-- At height `level (tower k) = tower k * tower k + 1`, `pairWord 1 (tower k)`
acts linearly by multiplication by `tower k` on every power `2 ^ j` with `j ≤ 2 ^ k`. -/
theorem pairWord_one_pow_act (k j : ℕ) (hj : j ≤ 2 ^ k) :
    actN (Width.level (tower k)) (pairWord 1 (tower k)) (2 ^ j) = 2 ^ j * tower k := by
  obtain ⟨s, a1, aq⟩ := Width.pair_square (q := tower k) ⟨2 ^ k, rfl⟩ (returns_tower k)
  have h0 : actN (Width.level (tower k)) (pairWord 1 (tower k)) 0 = 0 :=
    actN_fix (by rw [s]; decide)
  exact pow_act_exact h0 a1 aq (Nat.lt_succ_self _) (2 ^ k - j) j (by omega)

/-- For every `k : ℕ`, `pairWord 1 (tower k)` sends `2` to `2 * tower k`
at height `level (tower k)`. -/
theorem pairWord_one_act_two (k : ℕ) :
    actN (Width.level (tower k)) (pairWord 1 (tower k)) 2 = 2 * tower k := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  simpa using pairWord_one_pow_act k 1 h1

/-! ## Section 3: Exact action of `pairWord 4 (tower k)` at indices `4, 8, 16` -/

private theorem sixteen_le_tower {k : ℕ} (hk : 2 ≤ k) : 16 ≤ tower k := by
  unfold tower
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  calc 16 = 2 ^ 4 := by norm_num
  _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by decide) h4

private theorem dvd_sixteen_sub {q : ℕ} (hq : 16 ≤ q) : 2 ^ (0 + 4) ∣ (2 ^ q - 16) := by
  have h4 : 4 ≤ q := by omega
  have hdvd : 2 ^ 4 ∣ 2 ^ q := pow_dvd_pow 2 h4
  have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
  rw [Nat.zero_add]
  exact Nat.dvd_sub hdvd (by rw [h16])

private theorem pairWord_four_at_level {k : ℕ} (hk : 2 ≤ k) :
    let q := tower k
    let N := Width.level q
    Width.cell N (2 ^ q - 16) 14 = 2 ^ q - 2 ∧
    sigN N (pairWord 4 q) = 4 ∧
    actN N (pairWord 4 q) 4 = q ∧
    actN N (pairWord 4 q) 8 = 2 * q ∧
    actN N (pairWord 4 q) 16 = q * q := by
  intro q N
  have hq16 : 16 ≤ q := sixteen_le_tower hk
  have hqN : q < N := by
    change q < q * q + 1
    nlinarith
  have hqqN : q * q < N := Nat.lt_succ_self _
  have h17N : 17 ≤ N := by
    change 17 ≤ q * q + 1
    nlinarith
  have h2q : 16 < 2 ^ q := by
    have : 2 ^ 4 < 2 ^ q := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have h2qN : 2 ^ q < 2 ^ N := Nat.pow_lt_pow_right (by decide) hqN
  have h14N : 14 ≤ 2 ^ N := by
    have : 14 < 2 ^ q := by omega
    omega
  obtain ⟨s1, a1, aq⟩ := Width.pair_square (q := q) ⟨2 ^ k, rfl⟩ (returns_tower k)
  have a2 : actN N (pairWord 1 q) 2 = 2 * q := pairWord_one_act_two k
  have atop : actN N (pairWord 1 q) (q * q) = N := by
    have hlt : q < q * q := by nlinarith
    have hact := actN_strict_active (N := N) (a := pairWord 1 q) hlt (aq.trans_lt hqqN)
    rw [aq] at hact
    have hle : actN N (pairWord 1 q) (q * q) ≤ N :=
      (actN_mono N (pairWord 1 q) hqqN.le).trans_eq (actN_cap N _)
    exact le_antisymm hle hact
  have hW1 : W (2 ^ q - 16 + 14 * 2 ^ 0) = pairWord 1 q := by
    change shiftWord (2 ^ q - 16 + 14 * 1 - 1) = shiftWord (2 ^ q - 2 ^ 1 - 1)
    congr 1
    omega
  have hW4 : W (2 ^ q - 16) = pairWord 4 q := by
    change shiftWord (2 ^ q - 16 - 1) = shiftWord (2 ^ q - 2 ^ 4 - 1)
    rfl
  have hW1' : W (2 ^ q - 2) = pairWord 1 q := by
    change shiftWord (2 ^ q - 2 - 1) = shiftWord (2 ^ q - 2 ^ 1 - 1)
    rfl
  have hKdiv : 2 ^ (0 + 4) ∣ (2 ^ q - 16) := dvd_sixteen_sub hq16
  have hsize : 2 ^ q - 16 + 14 * 2 ^ 0 < 2 ^ N := by omega
  have hchase := chase (N := N) (b := 0) (k := 2 ^ q - 16) (ctx0 h17N) hKdiv hsize
    (O1 := q) (O2 := q * q) (by rw [hW1]; exact a1) (by omega)
    (by rw [hW1]; exact aq) (by rw [hW1]; exact atop)
  have hrun : Width.cell N (2 ^ q - 16) 14 = 2 ^ q - 2 := by
    have h := row (N := N) (b := 0) (k := 2 ^ q - 16) (ctx0 h17N) hKdiv
      (by omega) (m := 13) hsize hchase 14 (by decide) (by decide)
    have heq1 : 2 ^ q - 16 + 2 ^ 0 - 1 = 2 ^ q - 16 := by omega
    have heq2 : 2 ^ q - 16 + 14 * 2 ^ 0 = 2 ^ q - 2 := by omega
    rwa [heq1, heq2] at h
  obtain ⟨_, hprod⟩ := prod_act (N := N) (a := 2 ^ q - 16) (g := 14) (c := 2 ^ q - 2)
    ⟨by omega, by omega⟩ ⟨by decide, h14N⟩ ⟨by omega, by omega⟩ hrun
  obtain ⟨s4, a4⟩ := pair_actions (N := N) (show 4 < q by omega) hqN
  obtain ⟨_, _, w14_2, w14_4⟩ := w14 h17N
  have hfix2 : actN N (pairWord 4 q) 2 = 2 := actN_fix (by rw [s4]; decide)
  have h8 : actN N (pairWord 4 q) 8 = 2 * q := by
    have h := hprod 2
    rw [hW1', hW4, hfix2, a2, w14_2] at h
    exact h.symm
  have h16 : actN N (pairWord 4 q) 16 = q * q := by
    have h := hprod 4
    rw [hW1', hW4, a4, aq, w14_4] at h
    exact h.symm
  exact ⟨hrun, s4, a4, h8, h16⟩

/-- For every `k ≥ 2` and every height `M > 2 * tower k`, `pairWord 4 (tower k)`
has critical point `4` and maps `4 ↦ tower k` and `8 ↦ 2 * tower k`. -/
theorem pairWord_four_act_eight {k M : ℕ} (hk : 2 ≤ k) (hM : 2 * tower k < M) :
    sigN M (pairWord 4 (tower k)) = 4 ∧
    actN M (pairWord 4 (tower k)) 4 = tower k ∧
    actN M (pairWord 4 (tower k)) 8 = 2 * tower k := by
  have hq16 : 16 ≤ tower k := sixteen_le_tower hk
  have h2qN : 2 * tower k < Width.level (tower k) := by
    change 2 * tower k < tower k * tower k + 1
    nlinarith
  obtain ⟨_, s4, a4, a8, _⟩ := pairWord_four_at_level hk
  refine ⟨sigN_transfer s4 (by omega) (by omega),
    actN_transfer a4 (by omega) (by omega),
    actN_transfer a8 h2qN hM⟩

/-- For every `k ≥ 2` and every height `M > tower k * tower k`, `pairWord 4 (tower k)`
maps `16 ↦ tower k * tower k`. -/
theorem pairWord_four_act_sixteen {k M : ℕ} (hk : 2 ≤ k) (hM : tower k * tower k < M) :
    actN M (pairWord 4 (tower k)) 16 = tower k * tower k := by
  obtain ⟨_, _, _, _, a16⟩ := pairWord_four_at_level hk
  exact actN_transfer a16 (Nat.lt_succ_self _) hM

/-! ## Section 4: Unconditional lower bounds and exact minima -/

/-- Any word `u` with `sigN M u = 4`, `actN M u 4 = q`, and `actN M u 8 < M`
satisfies `2 * q ≤ actN M u 8`. -/
theorem act_eight_lower_bound {M q : ℕ} {u : LTerm}
    (hs : sigN M u = 4) (h4 : actN M u 4 = q) (h8 : actN M u 8 < M) :
    2 * q ≤ actN M u 8 := by
  have h0 : actN M u 0 = 0 := actN_fix (by rw [hs]; decide)
  have hstep := stretch_step (N := M) (f := u) (n := 2) (by simpa using h8)
  norm_num at hstep
  omega

/-- For any `k ≥ 2`, any word `u` with `sigN M u = 4`, `actN M u 4 = tower k`,
and `actN M u 16 < M` satisfies `tower k * tower k ≤ actN M u 16`. -/
theorem act_sixteen_lower_bound {k M : ℕ} {u : LTerm} (hk : 2 ≤ k)
    (hs : sigN M u = 4) (h4 : actN M u 4 = tower k) (h16 : actN M u 16 < M) :
    tower k * tower k ≤ actN M u 16 := by
  have hq16 : 16 ≤ tower k := sixteen_le_tower hk
  have h16M : 16 < M := lt_of_not_ge fun e => h16.ne (actN_sat e _)
  have h1 : actN M u 1 = 1 := actN_fix (by rw [hs]; decide)
  have htr : Triple 1 (tower k) (actN M u 16) := by
    have ht := (jump_tower 1).transport (N := M) (f := u) (by decide) (by decide) h16M h16
    simpa [tower, h1, h4] using ht
  set z := actN M u 16
  have hqz : tower k < z := by
    have hlt := actN_strict_active (N := M) (a := u) (show 4 < 16 by decide)
      ((actN_mono M u (show 4 ≤ 16 by decide)).trans_lt h16)
    rwa [h4] at hlt
  obtain ⟨w, sw, _, wq⟩ :=
    (triple_iff (N := z + 1) (by omega) (by omega) (Nat.lt_succ_self z)).mp htr
  have hsq := (Slide.zero (2 ^ (2 ^ k))).square (n := 2 ^ k) (returns_tower k) w
    (by simpa [tower] using sw.trans_lt (show 1 < tower k by omega))
    (by simpa [tower] using (actN_fix (by rw [sw]; decide)).trans_lt (show 0 < tower k by omega))
    (by
      change actN (z + 1) w (0 + tower k) < z + 1
      rw [Nat.zero_add, wq]
      exact Nat.lt_succ_self z)
  change 0 + tower k * tower k ≤ actN (z + 1) w (0 + tower k) at hsq
  rw [Nat.zero_add, Nat.zero_add, wq] at hsq
  exact hsq

/-- Exact unconditional minima at indices `8` and `16` for every `k ≥ 2`, `q = tower k`. -/
theorem pairWord_four_minima {k : ℕ} (hk : 2 ≤ k) :
    (∀ M, 2 * tower k < M →
      sigN M (pairWord 4 (tower k)) = 4 ∧
      actN M (pairWord 4 (tower k)) 4 = tower k ∧
      actN M (pairWord 4 (tower k)) 8 = 2 * tower k ∧
      ∀ u, sigN M u = 4 → actN M u 4 = tower k → actN M u 8 < M →
        2 * tower k ≤ actN M u 8) ∧
    (∀ M, tower k * tower k < M →
      actN M (pairWord 4 (tower k)) 16 = tower k * tower k ∧
      ∀ u, sigN M u = 4 → actN M u 4 = tower k → actN M u 16 < M →
        tower k * tower k ≤ actN M u 16) := by
  refine ⟨fun M hM => ?_, fun M hM => ?_⟩
  · obtain ⟨s4, a4, a8⟩ := pairWord_four_act_eight hk hM
    exact ⟨s4, a4, a8, fun u hs h4 h8 => act_eight_lower_bound hs h4 h8⟩
  · exact ⟨pairWord_four_act_sixteen hk hM,
      fun u hs h4 h16 => act_sixteen_lower_bound hk hs h4 h16⟩

/-! ## Section 5: Specialization to `q = 256` and obstruction to `no_least_of_returns` -/

/-- For every `k ≥ 3`, no integer `y` in `(tower k, 2 * tower k]` satisfies `Returns y 4`. -/
theorem no_returns_four_between_tower_and_double {k y : ℕ} (hk : 3 ≤ k)
    (hlo : tower k < y) (hhi : y ≤ 2 * tower k) : ¬ Returns y 4 := by
  intro hr
  have hq16 : 16 ≤ tower k := sixteen_le_tower (by omega)
  have hsq := hr.no_square_cross (n := 2 ^ k) (returns_tower k)
    (by decide) (by change 4 < tower k; omega) hlo
  change tower k * tower k ≤ y at hsq
  nlinarith

/-- Specialization to `q = 256` (`k = 3`): exact unconditional minima `512` at index `8`
and `65536` at index `16`, attained by `pairWord 4 256`. -/
theorem pairWord_four_256_minima :
    (∀ M, 512 < M →
      sigN M (pairWord 4 256) = 4 ∧
      actN M (pairWord 4 256) 4 = 256 ∧
      actN M (pairWord 4 256) 8 = 512 ∧
      ∀ u, sigN M u = 4 → actN M u 4 = 256 → actN M u 8 < M →
        512 ≤ actN M u 8) ∧
    (∀ M, 65536 < M →
      actN M (pairWord 4 256) 16 = 65536 ∧
      ∀ u, sigN M u = 4 → actN M u 4 = 256 → actN M u 16 < M →
        65536 ≤ actN M u 16) := by
  have ht3 : tower 3 = 256 := by unfold tower; norm_num
  simpa [ht3] using pairWord_four_minima (k := 3) (by decide)

/-- Obstruction to `GeminiSeedTransport.no_least_of_returns` on `pairWord 4 256`
(and on any word `u` attaining `actN M u 8 = 512`): no `y` with `512 ≤ y ≤ 512`
satisfies `Returns y 4`. -/
theorem pairWord_four_256_blocks_returns_descent {M : ℕ} (hM : 512 < M) :
    ¬ ∃ y, 512 ≤ y ∧ y ≤ actN M (pairWord 4 256) 8 ∧ Returns y 4 := by
  rintro ⟨y, hlo, hhi, hr⟩
  have h8 : actN M (pairWord 4 256) 8 = 512 := (pairWord_four_256_minima.1 M hM).2.2.1
  rw [h8] at hhi
  have ht3 : tower 3 = 256 := by unfold tower; norm_num
  exact no_returns_four_between_tower_and_double (k := 3) (by decide)
    (by rw [ht3]; omega) (by rw [ht3]; omega) hr

end LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima

#print axioms LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.pairWord_one_pow_act
#print axioms LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.pairWord_four_act_eight
#print axioms LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.pairWord_four_act_sixteen
#print axioms LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.act_eight_lower_bound
#print axioms LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.act_sixteen_lower_bound
#print axioms LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.pairWord_four_minima
#print axioms LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.no_returns_four_between_tower_and_double
#print axioms LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.pairWord_four_256_minima
#print axioms LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.pairWord_four_256_blocks_returns_descent
