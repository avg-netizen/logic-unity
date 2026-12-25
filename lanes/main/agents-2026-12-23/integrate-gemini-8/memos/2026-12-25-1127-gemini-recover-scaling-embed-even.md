# Row 12 (`RECOVER`): Exact Even-`r` Characterization of `ScalingEmbed 3 r` & `ScalingEmbed 4 r`, Strong-Mover Alignment, and 3-Entry Reduction of `ScalingEmbed 5 (2t)`

**Lean module**: `LogicUnity.CrossRepo.GeminiRecoverScalingEmbedEven` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverScalingEmbedEven.lean`, compiles with `exit 0` under `/srv/vault/projects/gemini-mcp/bin/lean -j2`, no `sorry`, no `native_decide`, no `RoadFiniteProofOrder`).

## Main Lean Statements (with all hypotheses)

```lean
theorem scalingEmbed_three_iff_even (r : ℕ) : ScalingEmbed 3 r ↔ Even r

theorem scalingEmbed_four_iff_even (r : ℕ) : ScalingEmbed 4 r ↔ Even r

theorem scalingEmbed_not_of_odd {m r : ℕ} (hm : 3 ≤ m) (hodd : Odd r) :
    ¬ ScalingEmbed m r

theorem num_mul_agree_three_of_even {o : Ordinal.{u}} {ho : Order.IsSuccPrelimit o} (z : Self ho)
    (t : ℕ) :
    ∀ k, 0 < k → k ≤ 8 →
      Agree (universeAlgebra ho) (gamma (universeAlgebra ho) z (2 * t + 2))
        (num (universeAlgebra ho) (num (universeAlgebra ho) z (2 ^ (2 * t))) k)
        (num (universeAlgebra ho) z (k * 2 ^ (2 * t)))

theorem num_mul_agree_four_of_even {o : Ordinal.{u}} {ho : Order.IsSuccPrelimit o} (z : Self ho)
    (t : ℕ) :
    ∀ k, 0 < k → k ≤ 16 →
      Agree (universeAlgebra ho) (gamma (universeAlgebra ho) z (2 * t + 3))
        (num (universeAlgebra ho) (num (universeAlgebra ho) z (2 ^ (2 * t))) k)
        (num (universeAlgebra ho) z (k * 2 ^ (2 * t)))

theorem shiftMatches4_iff_scalingEmbed_five_of_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (∀ k, 1 ≤ k → k ≤ 16 →
      iterApp (value (2 ^ (n + 1))) (2 ^ (n - 4)) k = k * 2 ^ (n - 4)) ↔
      ScalingEmbed 5 (n - 4)

theorem blockShift_five_even_of_ge_four (t : ℕ) :
    ∀ a, 4 ≤ a → a < 32 →
      value (2 ^ (5 + 2 * t)) (a * 2 ^ (2 * t)) (2 ^ (2 * t)) = (a + 1) * 2 ^ (2 * t)

theorem scalingEmbed_five_even_iff_three_entries (t : ℕ) :
    ScalingEmbed 5 (2 * t) ↔
      value (2 ^ (5 + 2 * t)) (2 ^ (2 * t)) (2 ^ (2 * t)) = 2 * 2 ^ (2 * t) ∧
      value (2 ^ (5 + 2 * t)) (2 * 2 ^ (2 * t)) (2 ^ (2 * t)) = 3 * 2 ^ (2 * t) ∧
      value (2 ^ (5 + 2 * t)) (3 * 2 ^ (2 * t)) (2 ^ (2 * t)) = 4 * 2 ^ (2 * t)

theorem three_step_iff_period_eight (t : ℕ) :
    value (2 ^ (5 + 2 * t)) (3 * 2 ^ (2 * t)) (2 ^ (2 * t)) = 4 * 2 ^ (2 * t) ↔
      FirstHit (2 ^ (5 + 2 * t)) (3 * 2 ^ (2 * t)) (8 * 2 ^ (2 * t))

theorem scalingEmbed_five_even_iff_three_periods (t : ℕ) :
    ScalingEmbed 5 (2 * t) ↔
      FirstHit (2 ^ (5 + 2 * t)) (2 ^ (2 * t)) (8 * 2 ^ (2 * t)) ∧
      FirstHit (2 ^ (5 + 2 * t)) (2 * 2 ^ (2 * t)) (8 * 2 ^ (2 * t)) ∧
      FirstHit (2 ^ (5 + 2 * t)) (3 * 2 ^ (2 * t)) (8 * 2 ^ (2 * t))
```

**Scope verdict**: This settles the `ScalingEmbed 3 r ↔ Even r`, `ScalingEmbed 4 r ↔ Even r`, universal odd-`r` obstruction (`m ≥ 3`), unconditional all-`t` strong-mover numeral alignment up to `γ_z(2t + 3)`, and unconditional even-`n` `ShiftMatches4 n ↔ ScalingEmbed 5 (n - 4)` parts of our claim completely, and reduces `ScalingEmbed 5 (2t)` from 31 rows to the 3 entries/periods `a ∈ {1, 2, 3}` (rather than 1); it settles only a structural sub-problem of Row 12 (`RECOVER`), not Row 12 itself [Lean].

## What Is Still Open

1. **Reducing `{1, 2, 3}` to `{3}` for `ScalingEmbed 5 (2t)`**: Exhaustive finite-model search on the 32-element subalgebra `{d, 2d, ..., 32d}` shows that modifying row `1` (`1*1 = 18`) or row `2` (`2*1 = 19`) in `A_5` while keeping `3*1 = 4` still satisfies all left-distributivity identities on `{1..32}` [computation], so any proof that `(3d)*d = 4d` forces `d*d = 2d` and `(2d)*d = 3d` must use ambient `A_{5 + 2t}` structure outside the `d`-multiples [hand].
2. **Exact mod-4 periodicity of `ScalingEmbed 5 (2t)`**: Direct computation of `A_4..A_{11}` shows `ScalingEmbed 5 r` holds for `r ∈ {0, 4}` and fails at `a = 3` (`(3d)*d = 20d`) for `r ∈ {2, 6}` [computation]; proving `ScalingEmbed 5 (4t)` and `¬ ScalingEmbed 5 (4t + 2)` for all `t` remains open [conj].
3. **Full Row 12 (`RECOVER`)**: All-`n` recovery of the `F_n` self-application atlas (and the remaining open bands of stage `n = 7` plus stages `n ≥ 8`) remains open [source].

## Axiom Audit (verbatim `#print axioms` output)

```
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedEven.scalingEmbed_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedEven.scalingEmbed_mono_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedEven.scalingEmbed_three_iff_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedEven.scalingEmbed_four_iff_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedEven.scalingEmbed_not_of_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedEven.num_mul_agree_three_of_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedEven.num_mul_agree_four_of_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedEven.shiftMatches4_iff_scalingEmbed_five_of_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedEven.blockShift_five_even_of_ge_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedEven.scalingEmbed_five_even_iff_three_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedEven.three_step_iff_period_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedEven.scalingEmbed_five_even_iff_three_periods' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof Outline & Key Mechanisms

- **Exact `A_3` and `A_4` scaling laws** (`scalingEmbed_three_iff_even`, `scalingEmbed_four_iff_even`, `scalingEmbed_not_of_odd`): Combining `scalingEmbed_three_iff_self` (from the `A_m` scaling-embedding characterization [source]) with `eighth_row_parity` (`p_n(2^(n-3))` alternates between `2^(n-2)` at even `n` and `2^(n-1)` at odd `n` [Lean]) gives `ScalingEmbed 3 r ↔ Even r` [Lean]. For `m = 4`, at even `r = 2t > 0` (`n = 3 + r` odd, `m = 4 + r` even), `value_sub_three_self_next_even` gives `(2^r)*2^r = 2^(r+1)` in `A_m`, and left distributivity with `2^r * 2^r = 2*2^r` and `2^(r+1) * 2^(r+1) = 4*2^r` forces `(2*2^r)*2^r = 3*2^r`, while `value_quarter_row`, `value_half_sub_two_pow`, and `blockShift_upper_half_of_scalingEmbed` cover `a ∈ [3, 15]` [Lean]. Downward monotonicity `scalingEmbed_mono_left` then rules out all odd `r` for every `m ≥ 3` [Lean].
- **28-of-31 rows of `BlockShift 5 (2t)`** (`blockShift_five_even_of_ge_four`): At `n = 5 + 2t` (odd), `d = 2^(2t)`, `blockShift_upper_half_of_scalingEmbed` from `ScalingEmbed 4 (2t)` covers `a ∈ [16, 31]` [Lean]. For `a ∈ [4, 15]`, linear prefixes of `4d` (via `quarter_sub_two_pow_parity`), `8d` (via `value_quarter_row`), and `12d` (via `value_half_sub_two_pow`) combine with `hit_of_linear_prefix` and left distributivity to absorb any `+16d` projection ambiguity of `(c*d)*d` (`c ∈ {1, 2, 3}`) into the periods `16d, 16d, 8d` of `4d, 8d, 12d` [Lean].
- **3-period equivalence & exact row-`3d` equivalence** (`step_of_period_eight`, `three_step_iff_period_eight`, `scalingEmbed_five_even_iff_three_periods`): For `a ∈ {1, 2, 3}`, period `8d` forces `(a*d)*(4d) = 16d` and strict monotonicity on `[1, 8d]` forces `(a*d)*d < 16d`, pinning `(a*d)*d = (a+1)*d` from `ScalingEmbed 4 (2t)` [Lean]. Conversely, at `a = 3`, `(3d)*d = 4d` plus left distributivity with `d*d ≡ 2d (mod 8d)` and `(2d)*(2d) ≡ 4d (mod 8d)` (from `value 16 2 2 = 12`) yields `(3d)*(2d) = 8d` and `(3d)*(4d) = 16d < 32d`, forcing `p(3d) = 8d` [Lean].
