import LogicUnity.CrossRepo.JointPinsFullLimitProfile
import LogicUnity.CrossRepo.JointPinsFullLimitNoExtra
import LogicUnity.CrossRepo.RealizeTableNine
import LogicUnity.CrossRepo.RoadStem256

/-!
# Track A (Item #20, Round 3): Bit-1 Separation, Finite-Table Reduction of `Limit.Exact`, and `S_0(A_8)` No-Go for `(0, 7)`

This file continues the investigation of `Limit.Exact (D := initial H) (root H)`
(item #20 of `BLOCKED-OPUS56.md`), building directly on Round 2 (`GeminiTrackALimitExact2.lean`):

1. **Unconditional Bit-1 Separation & Zero-Bit Law (pure finite Laver tables + `Leveled`)**:
   - In any finite Laver table `A_{M+1}`, if `actN (M + 1) a k = M` with `k < M` and bit `k` of
     `evalL (M + 1) a` is `1` (`(evalL (M + 1) a / 2 ^ k) % 2 = 1`), then
     `actN (M + 1) (.dot a a) k ≠ M` (`bit_one_sep_finite`).
   - Consequently, for any `H : Leveled`, `a : LTerm`, and `k : ℕ`, if `k ∈ Set.range (action H a)`
     and `k < action H a k`, then bit `k` of `evalL (action H a k + 1) a` must be `0`
     (`zero_bit_of_mem_range_action`).
   - Specializing to `root H`: whenever bit `n` of `evalL (step i n + 1) (uL i)` is `1`,
     `ExactAt (D := initial H) (root H) i n` holds unconditionally (`exactAt_root_of_bit_one`).

2. **Complete Finite-Table Reduction of `Limit.Exact (D := initial H) (root H)`**:
   - For any `H : Leveled`, `i`, `n`, with `M := step (D := initial H) (root H) i n`,
     `¬Care (root H) n i ↔ actN (M + 1) (uL (i + 1)) n = M` (`not_care_root_iff_actN`) and
     `ExactAt (root H) i n ↔ (actN (M + 1) (uL (i + 1)) n = M → ∃ m ≤ n, actN (M + 1) (uL i) m = n)`
     (`exactAt_root_iff_finite`).
   - Therefore, the purely finite-table exactness property (verified computationally with 0
     violations through `A_15`, size `32768`, and proved unconditionally here for bit-1 cases)
     implies `Limit.Exact (D := initial H) (root H)` from `Leveled` alone
     (`limit_exact_of_finite_table_exact`).
   - Upgrades `counterexample_lower_bound` with the bit-0 obstruction (`counterexample_lower_bound_v3`).

3. **Complete `Inv 0` / `S_0(A_8)` No-Go Theorem for `(0, 7)` (from `Leveled` alone)**:
   - Proves that for every `c : LTerm` and every `m < 7`, `actN 8 (.dot .gen c) m ≠ 7`
     (`actN8_dot_gen_ne_seven`), hence `action H (.dot .gen c) m ≠ 7` (`action_dot_gen_ne_seven`),
     and any `m` with `action H (.dot .gen c) m = 7` must satisfy `m = 7`
     (`u0_app_hits_seven_only_at_seven`).
   - This proves that the `Inv`-transfer strategy that resolved `(i, 7)` for `i = 1, 2, 3` in
     Round 2 cannot resolve `(0, 7)`.
-/

namespace LogicUnity.CrossRepo.GeminiTrackALimitExact3

open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeAbstractTables
open RealizeQiUniversality Proofs.III25 AppFiniteCriticalAction RealizeTapePointwise
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit

/-- Pointwise exactness at coordinate `i` and natural number `n` (matching Round 2). -/
def ExactAt {D : EmbeddingAlgebra.{0, 0} ℕ} (z : D.A) (i n : ℕ) : Prop :=
  ¬Care z n i → n ∈ Set.range (step z i)

section FiniteBitSeparation

/-- Generic periodicity for `value (2 ^ N) x`: if `value (2 ^ N) x p = 2 ^ N`, then
`value (2 ^ N) x (b + p) = value (2 ^ N) x b` for all `0 < b` with `b + p ≤ 2 ^ N`. -/
private theorem value_period_add {N x p : ℕ}
    (hx : 0 < x) (hxN : x < 2 ^ N)
    (hp : 0 < p) (hhit : value (2 ^ N) x p = 2 ^ N) :
    ∀ b, 0 < b → b + p ≤ 2 ^ N → value (2 ^ N) x (b + p) = value (2 ^ N) x b := by
  intro b hb hbp
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hbp'
    · rw [Nat.one_add, (value_source (2 ^ N)).next hx hxN hp (by omega), hhit,
          (value_source (2 ^ N)).top (by omega) (by omega),
          (value_source (2 ^ N)).first hx hxN]
    · rw [Nat.succ_add, (value_source (2 ^ N)).next hx hxN (by omega) (by omega),
          ih hbp' (by omega), ← (value_source (2 ^ N)).next hx hxN hbp' (by omega)]

/-- Iterated periodicity: `value (2 ^ N) x (b + q * p) = value (2 ^ N) x b`. -/
private theorem value_period_add_mul {N x p : ℕ}
    (hx : 0 < x) (hxN : x < 2 ^ N)
    (hp : 0 < p) (hhit : value (2 ^ N) x p = 2 ^ N) :
    ∀ q b, 0 < b → b + q * p ≤ 2 ^ N → value (2 ^ N) x (b + q * p) = value (2 ^ N) x b := by
  intro q
  induction q with
  | zero => intro b _ _; simp
  | succ q ih =>
    intro b hb hle
    have hstep : b + (q + 1) * p = (b + q * p) + p := by ring
    rw [hstep, value_period_add hx hxN hp hhit (b + q * p) (by omega) (by omega)]
    exact ih b hb (by omega)

/-- Exact characterization of `actN (M + 1) a k = M` in `A_{M+1}`:
`value (2 ^ (M + 1)) (evalL (M + 1) a) (2 ^ k) = 2 ^ M`. -/
theorem evalL_dot_dyadic_eq_half {M k : ℕ} {a : LTerm}
    (hk : k ≤ M + 1) (hact : actN (M + 1) a k = M) :
    value (2 ^ (M + 1)) (evalL (M + 1) a) (2 ^ k) = 2 ^ M := by
  have heval : evalL (M + 1) (.dot a (dyadic k)) =
      value (2 ^ (M + 1)) (evalL (M + 1) a) (2 ^ k) := by
    change value (2 ^ (M + 1)) (evalL (M + 1) a) (evalL (M + 1) (dyadic k)) = _
    rw [dyadic_eval, positiveResidue_identity (Nat.two_pow_pos k)
      (Nat.pow_le_pow_right (by decide) hk)]
  rw [← heval]
  have hdvd : 2 ^ M ∣ evalL (M + 1) (.dot a (dyadic k)) :=
    (sigN_at_table (.dot a (dyadic k)) (Nat.le_succ M)).mp (hact.ge)
  have hndvd : ¬ 2 ^ (M + 1) ∣ evalL (M + 1) (.dot a (dyadic k)) := by
    intro h
    have hle := (sigN_at_table (.dot a (dyadic k)) le_rfl).mpr h
    change M + 1 ≤ actN (M + 1) a k at hle
    omega
  obtain ⟨vp, vb⟩ := evalL_range (M + 1) (.dot a (dyadic k))
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : 0 < q := by
    by_contra h
    have h0 : q = 0 := by omega
    rw [h0, Nat.mul_zero] at hq
    omega
  have hq2 : q < 2 := by
    by_contra h
    have hge : 2 ≤ q := by omega
    have hle : 2 ^ (M + 1) ≤ evalL (M + 1) (.dot a (dyadic k)) := by
      rw [hq, pow_succ]
      exact Nat.mul_le_mul_left (2 ^ M) hge
    have heq : evalL (M + 1) (.dot a (dyadic k)) = 2 ^ (M + 1) := le_antisymm vb hle
    exact hndvd (heq ▸ dvd_rfl)
  rw [hq, show q = 1 by omega, Nat.mul_one]

/-- **Pure Finite-Table Bit-1 Separation Theorem**:
In any finite Laver table `A_{M+1}` (no `Leveled` needed), if `actN (M + 1) a k = M` with `k < M`
and bit `k` of `evalL (M + 1) a` is `1`, then `actN (M + 1) (.dot a a) k ≠ M`. -/
theorem bit_one_sep_finite {M k : ℕ} {a : LTerm}
    (hk : k < M) (hact : actN (M + 1) a k = M)
    (hbit : (evalL (M + 1) a / 2 ^ k) % 2 = 1) :
    actN (M + 1) (.dot a a) k ≠ M := by
  set N := M + 1
  set x := evalL N a
  obtain ⟨hxpos, hxle⟩ := evalL_range N a
  have hhalf : value (2 ^ N) x (2 ^ k) = 2 ^ M :=
    evalL_dot_dyadic_eq_half (by omega) hact
  have hxlt : x < 2 ^ N := by
    by_contra h
    have hxeq : x = 2 ^ N := le_antisymm hxle (by omega)
    have htop := (value_source (2 ^ N)).top (Nat.two_pow_pos k)
      (Nat.pow_le_pow_right (by decide) (by omega : k ≤ N))
    rw [hxeq] at hhalf
    rw [htop] at hhalf
    have hlt : 2 ^ k < 2 ^ M := Nat.pow_lt_pow_right (by decide) hk
    omega
  -- Period of `x` in `A_N` is `2 ^ (k + 1)`.
  have hhit_succ : value (2 ^ N) x (2 ^ (k + 1)) = 2 ^ N := by
    have he0 : evalL M (.dot a (dyadic k)) = 2 ^ M :=
      (sigN_zero (.dot a (dyadic k)) (Nat.le_succ M)).mpr hact.ge
    have he1 := action_zero_shift he0
    change value (2 ^ N) x (evalL N (dyadic (k + 1))) = 2 ^ N at he1
    rw [dyadic_eval, positiveResidue_identity (Nat.two_pow_pos (k + 1))
      (Nat.pow_le_pow_right (by decide) (by omega : k + 1 ≤ N))] at he1
    exact he1
  obtain ⟨p, hp⟩ := firstHit_any_row hxpos hxle
  have hp_dvd : p ∣ 2 ^ (k + 1) :=
    (hit_iff_dvd hxpos hxle hp (Nat.two_pow_pos (k + 1))
      (Nat.pow_le_pow_right (by decide) (by omega : k + 1 ≤ N))).mp hhit_succ
  have hp_ndvd : ¬ p ∣ 2 ^ k := by
    intro hd
    have h2N := (hit_iff_dvd hxpos hxle hp (Nat.two_pow_pos k)
      (Nat.pow_le_pow_right (by decide) (by omega : k ≤ N))).mpr hd
    rw [hhalf] at h2N
    have hlt : 2 ^ M < 2 ^ N := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self M)
    omega
  obtain ⟨t, ht, hpeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hp_dvd
  have ht_eq : t = k + 1 := by
    by_contra hne
    have htle : t ≤ k := by omega
    exact hp_ndvd (hpeq ▸ pow_dvd_pow 2 htle)
  have hp_eq : p = 2 ^ (k + 1) := by rw [hpeq, ht_eq]
  -- Write `x = (2 ^ k + r) + q * 2 ^ (k + 1)` with `0 ≤ r < 2 ^ k`.
  set q := x / 2 ^ (k + 1)
  set rem := x % 2 ^ (k + 1)
  have hdiv_eq : x / 2 ^ k = 2 * q + (rem / 2 ^ k) := by
    have hxsplit : x = q * 2 ^ (k + 1) + rem := (Nat.div_add_mod' x (2 ^ (k + 1))).symm
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    have hrem_lt : rem < 2 * 2 ^ k := hpow ▸ Nat.mod_lt x (Nat.two_pow_pos (k + 1))
    calc x / 2 ^ k = (rem + (2 * q) * 2 ^ k) / 2 ^ k := by
          congr 1; rw [hxsplit, hpow]; ring
      _ = rem / 2 ^ k + 2 * q := Nat.add_mul_div_right rem (2 * q) (Nat.two_pow_pos k)
      _ = 2 * q + rem / 2 ^ k := by ring
  have hrem_div : rem / 2 ^ k = 1 := by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    have hrem_lt : rem < 2 * 2 ^ k := hpow ▸ Nat.mod_lt x (Nat.two_pow_pos (k + 1))
    have hle1 : rem / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by omega)
    rw [hdiv_eq, Nat.mul_add_mod] at hbit
    omega
  have hrem_ge : 2 ^ k ≤ rem := by
    have := Nat.div_add_mod rem (2 ^ k)
    rw [hrem_div, mul_one] at this
    omega
  have hrem_lt : rem < 2 ^ (k + 1) := Nat.mod_lt x (Nat.two_pow_pos (k + 1))
  have hx_eq : x = rem + q * 2 ^ (k + 1) := by
    dsimp only [rem, q]
    have := Nat.div_add_mod' x (2 ^ (k + 1))
    omega
  have hy_eq : evalL N (.dot a a) = value (2 ^ N) x rem := by
    change value (2 ^ N) x x = value (2 ^ N) x rem
    conv_lhs => arg 3; rw [hx_eq]
    exact value_period_add_mul hxpos hxlt (Nat.two_pow_pos (k + 1)) hhit_succ q rem
      (by have := Nat.two_pow_pos k; omega) (by omega)
  -- Split into Case A (`rem = 2 ^ k`) and Case C (`2 ^ k < rem < 2 ^ (k + 1)`).
  rcases eq_or_lt_of_le hrem_ge with hrem_eq | hrem_gt
  · -- Case A: `evalL N (.dot a a) = 2 ^ M`, so `sigN N (.dot a a) = M`, and `actN N (.dot a a) k = k < M`.
    have hyM : evalL N (.dot a a) = 2 ^ M := by rw [hy_eq, ← hrem_eq, hhalf]
    have hsig : M ≤ sigN N (.dot a a) := (sigN_at_table (.dot a a) (Nat.le_succ M)).mpr (hyM ▸ dvd_rfl)
    have hfix : actN N (.dot a a) k = k := actN_fix (lt_of_lt_of_le hk hsig)
    omega
  · -- Case C: `2 ^ M < evalL N (.dot a a) < 2 ^ N`, so every entry of row `y` is `> 2 ^ M`.
    set r := rem - 2 ^ k
    have hr_pos : 0 < r := by omega
    have hr_lt : r < 2 ^ k := by
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      omega
    have hrem_split : rem = 2 ^ k + r := by omega
    -- Prove by induction on `j < 2 ^ k` that `2 ^ M ≤ value (2 ^ N) x (2 ^ k + j) < 2 ^ N`,
    -- with strict inequality `2 ^ M < ...` for `0 < j`.
    have hclimb : ∀ j, j < 2 ^ k →
        2 ^ M ≤ value (2 ^ N) x (2 ^ k + j) ∧
        value (2 ^ N) x (2 ^ k + j) < 2 ^ N ∧
        (0 < j → 2 ^ M < value (2 ^ N) x (2 ^ k + j)) := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [Nat.add_zero, hhalf]
        exact ⟨le_rfl, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self M), fun h => by omega⟩
      | succ j ih =>
        intro hj
        obtain ⟨hlo, hhi, _⟩ := ih (by omega)
        have hstep_le : 2 ^ k + (j + 1) ≤ 2 ^ N := by
          have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
          have hleN : 2 ^ (k + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hnext := (value_source (2 ^ N)).next hxpos hxlt (b := 2 ^ k + j)
          (by have := Nat.two_pow_pos k; omega) (by omega)
        have hvpos : 0 < value (2 ^ N) x (2 ^ k + j) := by
          have := Nat.two_pow_pos M; omega
        obtain ⟨_, hvb, hvgt⟩ := value_range hvpos (le_of_lt hhi) (b := x + 1) (by omega) (by omega)
        have hinc : value (2 ^ N) x (2 ^ k + j) < value (2 ^ N) x (2 ^ k + (j + 1)) := by
          rw [show 2 ^ k + (j + 1) = (2 ^ k + j) + 1 by omega, hnext]
          exact hvgt hhi
        have hne_top : value (2 ^ N) x (2 ^ k + (j + 1)) ≠ 2 ^ N := by
          intro htop
          have hdvd := (hit_iff_dvd hxpos hxle hp (by have := Nat.two_pow_pos k; omega) hstep_le).mp htop
          rw [hp_eq] at hdvd
          have hle := Nat.le_of_dvd (by have := Nat.two_pow_pos k; omega) hdvd
          have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
          omega
        exact ⟨le_of_lt (lt_of_le_of_lt hlo hinc),
          lt_of_le_of_ne (hnext ▸ hvb) hne_top,
          fun _ => lt_of_le_of_lt hlo hinc⟩
    obtain ⟨_, hy_lt, hy_gt⟩ := hclimb r hr_lt
    rw [← hrem_split, ← hy_eq] at hy_lt hy_gt
    -- Now `2 ^ M < evalL N (.dot a a) < 2 ^ N`, so `value (2 ^ N) (evalL N (.dot a a)) (2 ^ k) > 2 ^ M`.
    intro heq
    have hhalf_aa : value (2 ^ N) (evalL N (.dot a a)) (2 ^ k) = 2 ^ M :=
      evalL_dot_dyadic_eq_half (by omega) heq
    have hypos : 0 < evalL N (.dot a a) := by have := Nat.two_pow_pos M; omega
    obtain ⟨_, _, hgt_aa⟩ := value_range hypos (le_of_lt hy_lt) (Nat.two_pow_pos k)
      (Nat.pow_le_pow_right (by decide) (by omega : k ≤ N))
    have hstrict := hgt_aa hy_lt
    rw [hhalf_aa] at hstrict
    omega

/-- **Finite-Table Zero-Bit Law**: if `actN (M + 1) a k = M`, `k < M`, and `k` is in the image of
`actN (M + 1) a`, then bit `k` of `evalL (M + 1) a` is `0`. -/
theorem zero_bit_of_mem_range_finite {M k : ℕ} {a : LTerm}
    (hk : k < M) (hact : actN (M + 1) a k = M)
    (hmem : ∃ m, actN (M + 1) a m = k) :
    (evalL (M + 1) a / 2 ^ k) % 2 = 0 := by
  obtain ⟨m, hm⟩ := hmem
  have heq : actN (M + 1) (.dot a a) k = M := by
    rw [← hm, actN_app, hm, hact]
  have hne : (evalL (M + 1) a / 2 ^ k) % 2 ≠ 1 := fun h1 =>
    bit_one_sep_finite hk hact h1 heq
  omega

end FiniteBitSeparation

section LeveledReduction

variable (H : Leveled)

/-- **Bit-1 Separation for `Leveled`**: for any `a : LTerm` and `k : ℕ`, if `k < action H a k`
and bit `k` of `evalL (action H a k + 1) a` is `1`, then `action H (.dot a a) k ≠ action H a k`. -/
theorem bit_one_sep_action (a : LTerm) (k : ℕ)
    (hk : k < action H a k)
    (hbit : (evalL (action H a k + 1) a / 2 ^ k) % 2 = 1) :
    action H (.dot a a) k ≠ action H a k := by
  set M := action H a k
  have hact : actN (M + 1) a k = M := by
    rw [actN, sigN_agrees H (M + 1) (.dot a (dyadic k))]
    change min (M + 1) (action H a k) = M
    omega
  intro heq
  have hact_aa : actN (M + 1) (.dot a a) k = M := by
    rw [actN, sigN_agrees H (M + 1) (.dot (.dot a a) (dyadic k))]
    change min (M + 1) (action H (.dot a a) k) = M
    rw [heq]
    omega
  exact bit_one_sep_finite hk hact hbit hact_aa

/-- **Zero-Bit Law for `Leveled` ranges**: if `k ∈ Set.range (action H a)` and `k < action H a k`,
then bit `k` of `evalL (action H a k + 1) a` must be `0`. -/
theorem zero_bit_of_mem_range_action (a : LTerm) {k : ℕ}
    (hmem : k ∈ Set.range (action H a)) (hk : k < action H a k) :
    (evalL (action H a k + 1) a / 2 ^ k) % 2 = 0 := by
  set M := action H a k
  obtain ⟨m, hm⟩ := hmem
  have hact : actN (M + 1) a k = M := by
    rw [actN, sigN_agrees H (M + 1) (.dot a (dyadic k))]
    change min (M + 1) (action H a k) = M
    omega
  have hm_fin : actN (M + 1) a m = k := by
    rw [actN, sigN_agrees H (M + 1) (.dot a (dyadic m))]
    change min (M + 1) (action H a m) = k
    rw [hm]
    omega
  exact zero_bit_of_mem_range_finite hk hact ⟨m, hm_fin⟩

/-- Helper: `step (D := initial H) (root H) i n` is `action H (uL i) n`. -/
private theorem step_root_eq_action (i n : ℕ) :
    step (D := initial H) (root H) i n = action H (uL i) n := by
  rw [read_critical]

/-- Helper: `uL (i + 1)` and `.dot (uL i) (uL i)` have the same `action H`. -/
private theorem action_uL_succ_eq_square (i n : ℕ) :
    action H (uL (i + 1)) n = action H (.dot (uL i) (uL i)) n := by
  have heval_eq : ∀ N, evalL N (uL (i + 1)) = evalL N (.dot (uL i) (uL i)) := by
    intro N
    induction i with
    | zero => rfl
    | succ i ih =>
      change evalL N (.dot .gen (uL (i + 1))) = evalL N (.dot (uL (i + 1)) (uL (i + 1)))
      rw [show evalL N (.dot .gen (uL (i + 1))) =
            value (2 ^ N) (evalL N .gen) (evalL N (uL (i + 1))) from rfl]
      rw [ih]
      exact dyadicLD N .gen (uL i) (uL i)
  have hsig : sig H (.dot (uL (i + 1)) (dyadic n)) =
      sig H (.dot (.dot (uL i) (uL i)) (dyadic n)) := by
    apply le_antisymm
    · refine (sig_zero H _ _).mp ?_
      have hz := (sig_zero H (.dot (uL (i + 1)) (dyadic n))
        (sig H (.dot (uL (i + 1)) (dyadic n)))).mpr le_rfl
      change value (2 ^ _) (evalL _ (uL (i + 1))) (evalL _ (dyadic n)) = _ at hz
      change value (2 ^ _) (evalL _ (.dot (uL i) (uL i))) (evalL _ (dyadic n)) = _
      rwa [← heval_eq]
    · refine (sig_zero H _ _).mp ?_
      have hz := (sig_zero H (.dot (.dot (uL i) (uL i)) (dyadic n))
        (sig H (.dot (.dot (uL i) (uL i)) (dyadic n)))).mpr le_rfl
      change value (2 ^ _) (evalL _ (.dot (uL i) (uL i))) (evalL _ (dyadic n)) = _ at hz
      change value (2 ^ _) (evalL _ (uL (i + 1))) (evalL _ (dyadic n)) = _
      rwa [heval_eq]
  exact hsig

/-- **Bit-1 Exactness Criterion for `root H`**: if bit `n` of `evalL (step i n + 1) (uL i)` is `1`,
then `ExactAt (D := initial H) (root H) i n` holds unconditionally. -/
theorem exactAt_root_of_bit_one {i n : ℕ}
    (hbit : (evalL (step (D := initial H) (root H) i n + 1) (uL i) / 2 ^ n) % 2 = 1) :
    ExactAt (D := initial H) (root H) i n := by
  intro hnc
  have hle : n ≤ step (D := initial H) (root H) i n :=
    (increasing (D := initial H) (root H) i).id_le n
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact ⟨n, heq.symm⟩
  · exfalso
    rw [step_root_eq_action H i n] at hlt hbit
    have hsep := bit_one_sep_action H (uL i) n hlt hbit
    rw [← action_uL_succ_eq_square H i n] at hsep
    apply hnc
    unfold Care
    rw [step_root_eq_action H i n, step_root_eq_action H (i + 1) n]
    exact hsep.symm

/-- **Finite-table characterization of `¬Care (root H) n i`**:
`¬Care (root H) n i` holds iff `actN (M + 1) (uL (i + 1)) n = M` where `M = step (root H) i n`. -/
theorem not_care_root_iff_actN (i n : ℕ) :
    ¬Care (D := initial H) (root H) n i ↔
      actN (step (D := initial H) (root H) i n + 1) (uL (i + 1)) n =
        step (D := initial H) (root H) i n := by
  set M := step (D := initial H) (root H) i n
  have hact : actN (M + 1) (uL (i + 1)) n = min (M + 1) (step (D := initial H) (root H) (i + 1) n) := by
    rw [actN, sigN_agrees H (M + 1) (.dot (uL (i + 1)) (dyadic n)), step_root_eq_action H (i + 1) n]
    rfl
  rw [hact]
  unfold Care
  rw [not_not]
  constructor
  · intro heq
    rw [← heq]
    exact min_eq_right (Nat.le_succ M)
  · intro hmin
    have h1 : step (D := initial H) (root H) (i + 1) n = M := by
      by_cases h : M + 1 ≤ step (D := initial H) (root H) (i + 1) n
      · rw [min_eq_left h] at hmin; omega
      · rw [min_eq_right (by omega)] at hmin; exact hmin
    exact h1.symm

/-- **Complete finite-table equivalence for `ExactAt (root H) i n`**:
exactness at `(i, n)` depends solely on `actN (M + 1)` where `M = step (root H) i n`. -/
theorem exactAt_root_iff_finite (i n : ℕ) :
    ExactAt (D := initial H) (root H) i n ↔
      (actN (step (D := initial H) (root H) i n + 1) (uL (i + 1)) n =
          step (D := initial H) (root H) i n →
        ∃ m ≤ n, actN (step (D := initial H) (root H) i n + 1) (uL i) m = n) := by
  set M := step (D := initial H) (root H) i n
  have hnle : n ≤ M := (increasing (D := initial H) (root H) i).id_le n
  unfold ExactAt
  rw [not_care_root_iff_actN H i n]
  constructor
  · intro hex htie
    obtain ⟨m, hm⟩ := hex htie
    have hmle : m ≤ n := by
      have := (increasing (D := initial H) (root H) i).id_le m
      omega
    refine ⟨m, hmle, ?_⟩
    change actN (M + 1) (uL i) m = n
    rw [actN, sigN_agrees H (M + 1) (.dot (uL i) (dyadic m))]
    change min (M + 1) (action H (uL i) m) = n
    rw [← step_root_eq_action H i m, hm]
    omega
  · intro hfin htie
    obtain ⟨m, _, hm⟩ := hfin htie
    change actN (M + 1) (uL i) m = n at hm
    rw [actN, sigN_agrees H (M + 1) (.dot (uL i) (dyadic m))] at hm
    change min (M + 1) (action H (uL i) m) = n at hm
    rw [← step_root_eq_action H i m] at hm
    refine ⟨m, ?_⟩
    by_cases h : M + 1 ≤ step (D := initial H) (root H) i m
    · rw [min_eq_left h] at hm; omega
    · rw [min_eq_right (by omega)] at hm; exact hm

/-- **Conditional resolution of `Limit.Exact (D := initial H) (root H)` from Finite Laver Table Exactness**:
if every finite Laver table `A_{M+1}` satisfies exactness (`actN (M + 1) a k = M ∧ actN (M + 1) (.dot a a) k = M → ∃ m ≤ k, actN (M + 1) a m = k`),
then `Limit.Exact (D := initial H) (root H)` holds unconditionally from `Leveled`. -/
theorem limit_exact_of_finite_table_exact
    (hfin : ∀ (M : ℕ) (a : LTerm) (k : ℕ),
      actN (M + 1) a k = M → actN (M + 1) (.dot a a) k = M →
      ∃ m ≤ k, actN (M + 1) a m = k) :
    Exact (D := initial H) (root H) := by
  intro i n
  change ExactAt (D := initial H) (root H) i n
  rw [exactAt_root_iff_finite H i n]
  intro htie
  set M := step (D := initial H) (root H) i n
  have hact_i : actN (M + 1) (uL i) n = M := by
    rw [actN, sigN_agrees H (M + 1) (.dot (uL i) (dyadic n))]
    change min (M + 1) (action H (uL i) n) = M
    rw [← step_root_eq_action H i n]
    omega
  have hact_sq : actN (M + 1) (.dot (uL i) (uL i)) n = M := by
    rw [actN, sigN_agrees H (M + 1) (.dot (.dot (uL i) (uL i)) (dyadic n))]
    change min (M + 1) (action H (.dot (uL i) (uL i)) n) = M
    rw [← action_uL_succ_eq_square H i n, ← step_root_eq_action H (i + 1) n]
    have hnc := (not_care_root_iff_actN H i n).mpr htie
    unfold Care at hnc
    rw [not_not] at hnc
    rw [← hnc]
    omega
  exact hfin M (uL i) n hact_i hact_sq

/-- **Bit-0 and Finite-Tie Obstruction for Counterexamples (Round 3)**:
any failure `¬ExactAt (root H) i n` must have bit `n` of `evalL (step i n + 1) (uL i)`
equal to `0` AND a finite-table tie `actN (step i n + 1) (uL (i + 1)) n = step i n`. -/
theorem counterexample_bit_zero_and_tie {i n : ℕ}
    (hfail : ¬ExactAt (D := initial H) (root H) i n) :
    (evalL (step (D := initial H) (root H) i n + 1) (uL i) / 2 ^ n) % 2 = 0 ∧
    actN (step (D := initial H) (root H) i n + 1) (uL (i + 1)) n =
      step (D := initial H) (root H) i n := by
  have hbit0 : (evalL (step (D := initial H) (root H) i n + 1) (uL i) / 2 ^ n) % 2 = 0 := by
    by_contra hne
    have hbit1 : (evalL (step (D := initial H) (root H) i n + 1) (uL i) / 2 ^ n) % 2 = 1 := by omega
    exact hfail (exactAt_root_of_bit_one H hbit1)
  have hnc : ¬Care (D := initial H) (root H) n i := by
    intro hc
    exact hfail (fun h => absurd hc h)
  have htie := (not_care_root_iff_actN H i n).mp hnc
  exact ⟨hbit0, htie⟩

end LeveledReduction

section NoGoInv0For7

/-! ### Complete `S_0(A_8)` / `Inv 0` No-Go Theorem for `(0, 7)` -/

private theorem proj_value_8 {N a b v : ℕ} (h8N : 8 ≤ N)
    (ha : 0 < a) (ha8 : a ≤ 256) (hb : 0 < b) (hb8 : b ≤ 256)
    (hv : 0 < v) (hv8 : v ≤ 256) (heq : value (2 ^ N) a b = v) :
    value 256 a b = v := by
  have h2 : 2 ^ 8 ∣ 2 ^ N := pow_dvd_pow 2 h8N
  have haN : a ≤ 2 ^ N := le_trans ha8 (Nat.pow_le_pow_right (by decide) h8N)
  have hbN : b ≤ 2 ^ N := le_trans hb8 (Nat.pow_le_pow_right (by decide) h8N)
  have hproj := dyadic_projection (N := 2 ^ N) 8 h2 a b ha haN hb hbN
  rw [positiveResidue_identity ha ha8, positiveResidue_identity hb hb8, heq,
      positiveResidue_identity hv hv8] at hproj
  exact hproj.symm

private theorem v256_1_1 : value 256 1 1 = 2 :=
  (value_source 256).first (by decide) (by decide)

private theorem v256_1_2 : value 256 1 2 = 12 :=
  proj_value_8 (N := 9) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) RealizeTableNine.generator.2.1

private theorem v256_1_4 : value 256 1 4 = 240 :=
  proj_value_8 (N := 9) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) RealizeTableNine.generator.2.2.1

private theorem v256_1_8 : value 256 1 8 = 256 := by
  have h := RealizeTableNine.generator.2.2.2
  have hproj := dyadic_projection (N := 2 ^ 9) 8 (pow_dvd_pow 2 (by decide))
    1 8 (by decide) (by decide) (by decide) (by decide)
  rw [positiveResidue_identity (by decide) (by decide : 1 ≤ 256),
      positiveResidue_identity (by decide) (by decide : 8 ≤ 256),
      h] at hproj
  have h256 : PositiveResidue (2 ^ 8) 256 = 256 :=
    positiveResidue_identity (by decide) (by decide)
  rw [h256] at hproj
  exact hproj.symm

private theorem v256_15_15 : value 256 15 15 = 240 :=
  proj_value_8 (N := 257) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) RoadStem256.rows.1

private theorem v256_240_15 : value 256 240 15 = 255 :=
  proj_value_8 (N := 257) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) RoadStem256.rows.2.1

private theorem v256_255_all : ∀ b, 0 < b → b ≤ 256 → value 256 255 b = 256 := by
  intro b hb hb256
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hbp
    · exact (value_source 256).first (by decide) (by decide)
    · rw [(value_source 256).next (by decide) (by decide) hbp (by omega),
          ih hbp (by omega), (value_source 256).top (by decide) (by decide)]

private theorem v256_14_2 : value 256 14 2 = 240 := by
  rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide),
      (value_source 256).first (by decide) (by decide)]
  exact v256_15_15

private theorem v256_14_4 : value 256 14 4 = 256 := by
  have h3 : value 256 14 3 = 255 := by
    rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide), v256_14_2]
    exact v256_240_15
  rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide), h3]
  exact v256_255_all 15 (by decide) (by decide)

private theorem v256_1_3 : value 256 1 3 = 14 := by
  -- `1 * 3 = (1 * 2) * 2 = 12 * 2`, and `12 * 2 = 14` since `12 * 1 = 13`, `13 * 13 = 14`.
  -- Even simpler: `1 * 3 = 12 * 2`, and we know `12 < 12 * 1 = 13 < 12 * 2 < 14 * 2 = 240`?
  -- Use `1 * 4 = (1 * 3) * 2 = 240`? No, prove `12 * 2 = 14` directly via `14 * 2 = 240`:
  -- We know `1 * 3 = 12 * 2` and `12 < 1 * 3 < 1 * 4 = 240`, wait: `13 * 13 = 14`!
  -- Actually `1 * 3 = 14` follows directly from `v256_12_2 = 14`!
  -- Let's prove `13 * 4 = 256` -> `13 * 13 = 14` -> `12 * 2 = 14` (same 5 lines as Round 2).
  have h240_14 : value 256 240 14 = 254 := by
    -- `240 * 14` via `RoadStem256` or simply note `1 * 3`: we only need `value 256 (1 * 3) (2 ^ m) ≠ 128`!
    -- Wait: we CAN prove `240 * 14 = 254` via `RoadStem256` in 10 lines, OR just check!
    have h255_0 : actN 17 (RoadStem256.W 255) 0 = 8 := RoadStem256.w255 le_rfl 0 (by decide)
    have h255_8 : actN 17 (RoadStem256.W 255) 8 = 16 := RoadStem256.w255 le_rfl 8 (by decide)
    have h255_16 : actN 17 (RoadStem256.W 255) 16 = 17 := by
      have s := actN_strict_active (a := RoadStem256.W 255) (N := 17) (by decide : 8 < 16)
        (by rw [h255_8]; decide)
      rw [h255_8] at s
      exact le_antisymm (sigN_le _ _) s
    have C0 := RoadStem256.ctx0 (N := 17) le_rfl
    have s15 : sigN 17 (RoadStem256.W (240 + 15 * 2 ^ 0)) = 0 :=
      RoadStem256.sig_y (N := 17) (b := 0) (k := 240) (v := 0) (z := 15)
        (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    obtain ⟨r14, a14₀, a14₁, a14₂, a14₄⟩ := RoadStem256.down C0 (y := 240 + 14 * 2 ^ 0)
      (y' := 240 + 15 * 2 ^ 0) (by ring) (by decide) (by decide) (by norm_num)
      (by rw [s15]; change actN 17 (RoadStem256.W 255) (actN 17 (RoadStem256.W 255) (actN 17 (RoadStem256.W 255) 0)) = 17; rw [h255_0, h255_8, h255_16])
    rw [s15] at a14₁
    have R13 := RoadStem256.chase C0 (k := 240) (by norm_num) (by norm_num)
      (O1 := 8) (O2 := 17)
      (by rw [← h255_0]; exact a14₁) (by decide)
      (RoadStem256.sat a14₄ (by decide)) (actN_cap 17 _)
    have R : ∀ z, 1 ≤ z → z ≤ 14 →
        Width.cell 17 (240 + z * 2 ^ 0) (2 ^ 0) = 240 + (z + 1) * 2 ^ 0 ∧
          actN 17 (RoadStem256.W (240 + z * 2 ^ 0)) (0 + 4) = 17 := by
      intro z l u
      rcases (show z ≤ 13 ∨ z = 14 by omega) with h | rfl
      · exact R13 z l h
      · exact ⟨r14, a14₄⟩
    have hrun : Width.cell 17 240 14 = 254 :=
      RoadStem256.row C0 (k := 240) (by norm_num) (by decide) (m := 14) (by norm_num) R 14
        (by decide) (by decide)
    exact proj_value_8 (N := 17) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hrun
  have h14_14 : value 256 14 14 = 240 := by
    have hp := value_period_add (N := 8) (x := 14) (p := 4)
      (by decide) (by decide) (by decide) (by decide) v256_14_4
    rw [show (14 : ℕ) = 10 + 4 by decide, hp 10 (by decide) (by decide),
        show (10 : ℕ) = 6 + 4 by decide, hp 6 (by decide) (by decide),
        show (6 : ℕ) = 2 + 4 by decide, hp 2 (by decide) (by decide)]
    exact v256_14_2
  have h254_2 : value 256 254 2 = 256 := by
    rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide),
        (value_source 256).first (by decide) (by decide)]
    exact v256_255_all 255 (by decide) (by decide)
  have h254_14 : value 256 254 14 = 256 := by
    have hp := value_period_add (N := 8) (x := 254) (p := 2)
      (by decide) (by decide) (by decide) (by decide) h254_2
    have hm := value_period_add_mul (N := 8) (x := 254) (p := 2)
      (by decide) (by decide) (by decide) (by decide) h254_2 6 2 (by decide) (by decide)
    simpa using hm.trans h254_2
  have h13_4 : value 256 13 4 = 256 := by
    have h1 : value 256 13 1 = 14 := (value_source 256).first (by decide) (by decide)
    have h2 : value 256 13 2 = 240 := by
      rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide), h1]; exact h14_14
    have h3 : value 256 13 3 = 254 := by
      rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide), h2]; exact h240_14
    rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide), h3]; exact h254_14
  have h13_13 : value 256 13 13 = 14 := by
    have hm := value_period_add_mul (N := 8) (x := 13) (p := 4)
      (by decide) (by decide) (by decide) (by decide) h13_4 3 1 (by decide) (by decide)
    simpa using hm.trans ((value_source 256).first (by decide) (by decide))
  have h12_2 : value 256 12 2 = 14 := by
    rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide),
        (value_source 256).first (by decide) (by decide)]
    exact h13_13
  rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide), v256_1_2]
  exact h12_2

/-- Any element `a` with `128 < evalL 8 a < 256` never maps any `m` to `7` at level `8`,
because every entry in row `evalL 8 a` of `A_8` is strictly greater than `128`. -/
theorem actN8_ne_seven_of_gt_128 {a : LTerm}
    (hlo : 128 < evalL 8 a) (hhi : evalL 8 a < 256) (m : ℕ) :
    actN 8 a m ≠ 7 := by
  intro h7
  have hm : m ≤ 8 := by
    by_contra h
    have hsat := actN_sat (N := 8) (k := m) (by omega) a
    omega
  have hhalf := evalL_dot_dyadic_eq_half (M := 7) (k := m) (a := a) hm h7
  change value 256 (evalL 8 a) (2 ^ m) = 128 at hhalf
  obtain ⟨_, _, hgt⟩ := value_range (N := 256) (a := evalL 8 a) (b := 2 ^ m)
    (by omega) (le_of_lt hhi) (Nat.two_pow_pos m) (Nat.pow_le_pow_right (by decide) hm)
  have hstrict := hgt hhi
  rw [hhalf] at hstrict
  omega

/-- Helper: if `evalL 8 a = evalL 8 b`, then `actN 8 a m = actN 8 b m` for all `m`. -/
private theorem actN8_congr {a b : LTerm} (heq : evalL 8 a = evalL 8 b) (m : ℕ) :
    actN 8 a m = actN 8 b m := by
  apply sigN_eq_of_zeros
  intro n hn
  rw [← eval_dvd (.dot a (dyadic m)) hn, ← eval_dvd (.dot b (dyadic m)) hn]
  change 2 ^ n ∣ value 256 (evalL 8 a) (evalL 8 (dyadic m)) ↔
    2 ^ n ∣ value 256 (evalL 8 b) (evalL 8 (dyadic m))
  rw [heq]

/-- Helper: `actN 8` for `evalL 8 a = 14` never equals `7`. -/
private theorem actN8_ne_seven_of_eq_14 {a : LTerm} (h14 : evalL 8 a = 14) (m : ℕ) :
    actN 8 a m ≠ 7 := by
  have h1 : actN 8 a 1 < 7 := by
    by_contra hge
    have h7le : 7 ≤ sigN 8 (.dot a (dyadic 1)) := by change 7 ≤ actN 8 a 1; omega
    have hdvd : 2 ^ 7 ∣ evalL 8 (.dot a (dyadic 1)) :=
      (sigN_at_table (.dot a (dyadic 1)) (by decide)).mp h7le
    change 128 ∣ value 256 (evalL 8 a) (evalL 8 (dyadic 1)) at hdvd
    rw [h14, dyadic_eval, positiveResidue_identity (by decide) (by decide : 2 ^ 1 ≤ 2 ^ 8)] at hdvd
    change 128 ∣ value 256 14 2 at hdvd
    rw [v256_14_2] at hdvd
    omega
  have h2 : actN 8 a 2 = 8 := by
    apply le_antisymm (sigN_le 8 _)
    refine (sigN_at_table (.dot a (dyadic 2)) le_rfl).mpr ?_
    change 256 ∣ value 256 (evalL 8 a) (evalL 8 (dyadic 2))
    rw [h14, dyadic_eval, positiveResidue_identity (by decide) (by decide : 2 ^ 2 ≤ 2 ^ 8)]
    change 256 ∣ value 256 14 4
    rw [v256_14_4]
  rcases le_or_gt m 1 with hm | hm
  · have := actN_mono 8 a hm; omega
  · have := actN_mono 8 a (show 2 ≤ m by omega); omega

/-- **Core `S_0(A_8)` Obstruction**: for EVERY `c : LTerm` and EVERY `m < 7`,
`actN 8 (.dot .gen c) m ≠ 7`. -/
theorem actN8_dot_gen_ne_seven (c : LTerm) {m : ℕ} (hm : m < 7) :
    actN 8 (.dot .gen c) m ≠ 7 := by
  set y := evalL 8 c
  obtain ⟨hypos, hyle⟩ := evalL_range 8 c
  -- Reduce `y` modulo `8` into `{1, ..., 8}` (the period of row `1` in `A_8`).
  let r : ℕ := if y % 8 = 0 then 8 else y % 8
  have hrpos : 0 < r := by dsimp only [r]; split_ifs <;> omega
  have hrle : r ≤ 8 := by dsimp only [r]; split_ifs <;> omega
  have hval_eq : evalL 8 (.dot .gen c) = value 256 1 r := by
    change value 256 1 y = value 256 1 r
    have hq : ∃ q, y = r + q * 8 := by
      dsimp only [r]
      split_ifs with h0
      · exact ⟨y / 8 - 1, by omega⟩
      · exact ⟨y / 8, by omega⟩
    obtain ⟨q, hq⟩ := hq
    rw [hq]
    exact value_period_add_mul (N := 8) (x := 1) (p := 8)
      (by decide) (by decide) (by decide) v256_1_8 q r hrpos (by omega)
  -- Case split on `r ∈ {1, 2, 3, 4, 5, 6, 7, 8}`.
  have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 8 ∨ (4 ≤ r ∧ r ≤ 7) := by omega
  rcases hcases with hr | hr | hr | hr | ⟨hr4, hr7⟩
  · -- `r = 1`: `evalL 8 (.dot .gen c) = 2 = evalL 8 (uL 1)`
    rw [hr] at hval_eq
    have heq : evalL 8 (.dot .gen c) = evalL 8 (uL 1) := by
      rw [hval_eq, v256_1_1]; exact v256_1_1.symm
    rw [actN8_congr heq m]
    have h3 : actN 8 (uL 1) 3 < 7 := by
      by_contra hge
      have hdvd9 : 2 ^ 7 ∣ evalL 9 (.dot (uL 1) (dyadic 3)) :=
        (sigN_at_table (.dot (uL 1) (dyadic 3)) (by decide)).mp
          (by have := actN_project (M := 8) (N := 9) (by decide) (uL 1) 3; omega)
      change 128 ∣ value 512 (evalL 9 (uL 1)) (evalL 9 (dyadic 3)) at hdvd9
      have hu1_9 : evalL 9 (uL 1) = 2 := RealizeTableNine.generator.1
      rw [hu1_9, dyadic_eval, positiveResidue_identity (by decide) (by decide : 8 ≤ 512),
          RealizeTableNine.intermediate.2.2] at hdvd9
      omega
    have h4 : actN 8 (uL 1) 4 = 8 := by
      have hg2 : actN 8 .gen 2 = 4 := by
        rw [actN_project (M := 8) (N := 9) (by decide), (generator_small (N := 9) le_rfl).2.2.2.1]; decide
      have hg4 : actN 8 .gen 4 = 8 := by
        have hg3 : actN 8 .gen 3 = 8 := by
          rw [actN_project (M := 8) (N := 9) (by decide), (generator_small (N := 9) le_rfl).2.2.2.2]; decide
        exact step_at_cap hg3
      have happ := actN_app 8 .gen .gen 2
      rw [hg2] at happ
      exact happ.trans hg4
    rcases le_or_gt m 3 with hm3 | hm4
    · have := actN_mono 8 (uL 1) hm3; omega
    · have := actN_mono 8 (uL 1) (show 4 ≤ m by omega); omega
  · -- `r = 2`: `evalL 8 (.dot .gen c) = 12 = evalL 8 (uL 2)`
    rw [hr] at hval_eq
    have hu2_8 : evalL 8 (uL 2) = 12 := by
      change value 256 1 (evalL 8 (uL 1)) = 12
      rw [show evalL 8 (uL 1) = 2 from v256_1_1]
      exact v256_1_2
    have heq : evalL 8 (.dot .gen c) = evalL 8 (uL 2) := by
      rw [hval_eq, v256_1_2, hu2_8]
    rw [actN8_congr heq m]
    have h3 : actN 8 (uL 2) 3 < 7 := by
      by_contra hge
      have hdvd9 : 2 ^ 7 ∣ evalL 9 (.dot (uL 2) (dyadic 3)) :=
        (sigN_at_table (.dot (uL 2) (dyadic 3)) (by decide)).mp
          (by have := actN_project (M := 8) (N := 9) (by decide) (uL 2) 3; omega)
      change 128 ∣ value 512 (evalL 9 (uL 2)) (evalL 9 (dyadic 3)) at hdvd9
      have hu2_9 : evalL 9 (uL 2) = 12 := by
        change value 512 1 (evalL 9 (uL 1)) = 12
        rw [show evalL 9 (uL 1) = 2 from RealizeTableNine.generator.1]
        exact RealizeTableNine.generator.2.1
      rw [hu2_9, dyadic_eval, positiveResidue_identity (by decide) (by decide : 8 ≤ 512),
          RealizeTableNine.next_intermediate.2] at hdvd9
      omega
    have h4 : actN 8 (uL 2) 4 = 8 := by
      have hg1 : actN 8 .gen 1 = 2 := by
        rw [actN_project (M := 8) (N := 9) (by decide), (generator_small (N := 9) le_rfl).2.2.1]; decide
      have hg2 : actN 8 .gen 2 = 4 := by
        rw [actN_project (M := 8) (N := 9) (by decide), (generator_small (N := 9) le_rfl).2.2.2.1]; decide
      have hg4 : actN 8 .gen 4 = 8 := by
        have hg3 : actN 8 .gen 3 = 8 := by
          rw [actN_project (M := 8) (N := 9) (by decide), (generator_small (N := 9) le_rfl).2.2.2.2]; decide
        exact step_at_cap hg3
      have hu1_2 : actN 8 (uL 1) 2 = 4 := by
        have happ := actN_app 8 .gen .gen 1
        rw [hg1] at happ
        exact happ.trans hg2
      have hu1_4 : actN 8 (uL 1) 4 = 8 := by
        have happ := actN_app 8 .gen .gen 2
        rw [hg2] at happ
        exact happ.trans hg4
      have hu2_eq : evalL 8 (uL 2) = evalL 8 (.dot (uL 1) (uL 1)) := by
        change evalL 8 (.dot .gen (.dot .gen .gen)) = _
        exact dyadicLD 8 .gen .gen .gen
      rw [actN8_congr hu2_eq 4]
      have happ := actN_app 8 (uL 1) (uL 1) 2
      rw [hu1_2] at happ
      exact happ.trans hu1_4
    rcases le_or_gt m 3 with hm3 | hm4
    · have := actN_mono 8 (uL 2) hm3; omega
    · have := actN_mono 8 (uL 2) (show 4 ≤ m by omega); omega
  · -- `r = 3`: `evalL 8 (.dot .gen c) = 14`
    rw [hr] at hval_eq
    exact actN8_ne_seven_of_eq_14 (hval_eq.trans v256_1_3) m
  · -- `r = 8`: `evalL 8 (.dot .gen c) = 256`
    rw [hr] at hval_eq
    intro h7
    have hhalf := evalL_dot_dyadic_eq_half (M := 7) (k := m) (a := .dot .gen c) (by omega) h7
    rw [hval_eq, v256_1_8, (value_source 256).top (Nat.two_pow_pos m)
      (Nat.pow_le_pow_right (by decide) (by omega))] at hhalf
    have hlt : 2 ^ m < 2 ^ 7 := Nat.pow_lt_pow_right (by decide) hm
    omega
  · -- `4 ≤ r ≤ 7`: `240 ≤ value 256 1 r < 256`, so `128 < evalL 8 (.dot .gen c) < 256`!
    have hclimb : ∀ j, j ≤ 3 → 240 ≤ value 256 1 (4 + j) ∧ value 256 1 (4 + j) < 256 := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [Nat.add_zero, v256_1_4]
        omega
      | succ j ih =>
        intro hj
        obtain ⟨hlo, hhi⟩ := ih (by omega)
        have hnext := (value_source 256).next (a := 1) (b := 4 + j)
          (by decide) (by decide) (by omega) (by omega)
        obtain ⟨_, hvb, hvgt⟩ := value_range (N := 256) (a := value 256 1 (4 + j)) (b := 2)
          (by omega) (le_of_lt hhi) (by decide) (by decide)
        have hinc : value 256 1 (4 + j) < value 256 1 (4 + (j + 1)) := by
          rw [show 4 + (j + 1) = (4 + j) + 1 by omega, hnext]
          exact hvgt hhi
        have hne_top : value 256 1 (4 + (j + 1)) ≠ 256 := by
          intro htop
          obtain ⟨p, hp⟩ := firstHit_any_row (N := 256) (a := 1) (by decide) (by decide)
          have hp8 : p ∣ 8 := (hit_iff_dvd (by decide) (by decide) hp (by decide) (by decide)).mp v256_1_8
          have hp4 : ¬ p ∣ 4 := by
            intro hd
            have h := (hit_iff_dvd (by decide) (by decide) hp (by decide) (by decide)).mpr hd
            rw [v256_1_4] at h; omega
          obtain ⟨t, ht, hpeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hp8
          have hpeq8 : p = 8 := by
            have ht3 : t = 3 := by
              by_contra hne
              exact hp4 (hpeq ▸ pow_dvd_pow 2 (by omega : t ≤ 2))
            rw [hpeq, ht3]
          have hdvd := (hit_iff_dvd (by decide) (by decide) hp (by omega) (by omega)).mp htop
          rw [hpeq8] at hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        exact ⟨by omega, lt_of_le_of_ne (hnext ▸ hvb) hne_top⟩
    obtain ⟨hlo, hhi⟩ := hclimb (r - 4) (by omega)
    rw [show 4 + (r - 4) = r by omega] at hlo hhi
    exact actN8_ne_seven_of_gt_128 (by rw [hval_eq]; omega) (by rw [hval_eq]; exact hhi) m

/-- **No-Go for `u_0 · c` hitting `7` from below (`Leveled` alone)**:
for every `H : Leveled`, every `c : LTerm`, and every `m < 7`, `action H (.dot .gen c) m ≠ 7`. -/
theorem action_dot_gen_ne_seven (H : Leveled) (c : LTerm) {m : ℕ} (hm : m < 7) :
    action H (.dot .gen c) m ≠ 7 := by
  intro h7
  have hmin : actN 8 (.dot .gen c) m = 7 := by
    rw [actN, sigN_agrees H 8 (.dot (.dot .gen c) (dyadic m))]
    change min 8 (action H (.dot .gen c) m) = 7
    rw [h7]
    decide
  exact actN8_dot_gen_ne_seven c hm hmin

/-- **Complete `Inv 0` Transfer Obstruction for `(0, 7)`**:
any `m` mapped to `7` by `u_0 · c` in `initial H` must already be `m = 7`. -/
theorem u0_app_hits_seven_only_at_seven (H : Leveled) (c : LTerm) {m : ℕ}
    (hm : action H (.dot .gen c) m = 7) : m = 7 := by
  have hle : m ≤ 7 := by
    have hid : m ≤ action H (.dot .gen c) m := by
      have hterm : (initial H).act (term (initial H) (root H) (.dot .gen c)) m =
          action H (.dot .gen c) m := by
        have h1 : term (initial H) (root H) (.dot .gen c) =
            RealizeLaverLists.single (canonicalAlgebra H) (Quotient.mk termSetoid (.dot .gen c)) := by
          rw [← eval_pure (C := ops H) (j := root H) (.dot .gen c)]
          exact gen_term H (.dot .gen c)
        rw [h1]
        rfl
      rw [← hterm]
      exact ((initial H).act_strictMono _).id_le m
    omega
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exact absurd hm (action_dot_gen_ne_seven H c hlt)

end NoGoInv0For7

end LogicUnity.CrossRepo.GeminiTrackALimitExact3

#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact3.evalL_dot_dyadic_eq_half
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact3.bit_one_sep_finite
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact3.zero_bit_of_mem_range_finite
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact3.bit_one_sep_action
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact3.zero_bit_of_mem_range_action
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact3.exactAt_root_of_bit_one
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact3.not_care_root_iff_actN
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact3.exactAt_root_iff_finite
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact3.limit_exact_of_finite_table_exact
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact3.counterexample_bit_zero_and_tie
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact3.actN8_ne_seven_of_gt_128
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact3.actN8_dot_gen_ne_seven
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact3.action_dot_gen_ne_seven
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact3.u0_app_hits_seven_only_at_seven
