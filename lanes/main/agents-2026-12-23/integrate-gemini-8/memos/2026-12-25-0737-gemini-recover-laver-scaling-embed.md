# Row 12 (`RECOVER`): Exact Laver-Table Scaling Embedding Equivalence, Universal Projection-Period Bound, and Strong-Mover Alignment

**Lean module**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverLaverScalingEmbed.lean` (`LogicUnity.CrossRepo.GeminiRecoverLaverScalingEmbed`, importing only `LogicUnity.CrossRepo.GeminiRecoverAtlasBridge`) `[Lean]`
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-0737-gemini-recover-laver-scaling-embed.md` (`DONE`)

## Main Lean Statements (Verbatim, All Hypotheses)

```lean
def ScalingEmbed (m r : ℕ) : Prop :=
  ∀ a b, 0 < a → a ≤ 2 ^ m → 0 < b → b ≤ 2 ^ m →
    value (2 ^ (m + r)) (a * 2 ^ r) (b * 2 ^ r) = 2 ^ r * value (2 ^ m) a b

def BlockShift (m r : ℕ) : Prop :=
  ∀ a, 0 < a → a < 2 ^ m →
    value (2 ^ (m + r)) (a * 2 ^ r) (2 ^ r) = (a + 1) * 2 ^ r

def IterAppLinear (m r : ℕ) : Prop :=
  ∀ k, 0 < k → k ≤ 2 ^ m →
    iterApp (value (2 ^ (m + r))) (2 ^ r) k = k * 2 ^ r

theorem scalingEmbed_iff_blockShift {m r : ℕ} :
    ScalingEmbed m r ↔ BlockShift m r

theorem blockShift_iff_iterAppLinear {m r : ℕ} :
    BlockShift m r ↔ IterAppLinear m r

theorem scalingEmbed_firstHit_iff {m r a p : ℕ} (hm : 1 ≤ m)
    (hE : ScalingEmbed m r) (ha : 0 < a) (ha_lt : a < 2 ^ m) :
    FirstHit (2 ^ m) a p ↔ FirstHit (2 ^ (m + r)) (a * 2 ^ r) (p * 2 ^ r)

theorem scalingEmbed_succ_iff_lower_half {m r : ℕ} (hm : 1 ≤ m)
    (hE : ScalingEmbed m r) :
    ScalingEmbed (m + 1) r ↔
      ∀ a, 0 < a → a < 2 ^ m →
        value (2 ^ (m + 1 + r)) (a * 2 ^ r) (2 ^ r) = (a + 1) * 2 ^ r

theorem period_le_two_pow_mul_proj {m n a p q : ℕ} (h : m ≤ n)
    (ha : 0 < a) (haN : a ≤ 2 ^ n)
    (hp : FirstHit (2 ^ n) a p)
    (hq : FirstHit (2 ^ m) (PositiveResidue (2 ^ m) a) q) :
    p ≤ 2 ^ (n - m) * q

theorem divisibility_propagates_up {m k d : ℕ} (hk : k ≤ m) (hd : d ∣ 2 ^ m)
    (hbase : ∀ a, 0 < a → a ≤ 2 ^ m → value (2 ^ m) a (2 ^ k) < 2 ^ m → d ∣ a) :
    ∀ r a, 0 < a → a ≤ 2 ^ (m + r) → value (2 ^ (m + r)) a (2 ^ (k + r)) < 2 ^ (m + r) → d ∣ a

theorem noLowLiveEven_of_allLiveMult {m : ℕ} (hm : 3 ≤ m)
    (hall : ∀ a, 0 < a → a ≤ 2 ^ m → value (2 ^ m) a (2 ^ (m - 3)) < 2 ^ m → 2 ^ (m - 3) ∣ a) :
    ∀ a, 0 < a → a < 2 ^ ((m + 1) - 4) →
      value (2 ^ (m + 1)) a (2 ^ ((m + 1) - 3)) = 2 ^ (m + 1)

theorem scalingEmbed_one (r : ℕ) : ScalingEmbed 1 r
theorem scalingEmbed_two (r : ℕ) : ScalingEmbed 2 r
theorem scalingEmbed_three_iff_self (r : ℕ) :
    ScalingEmbed 3 r ↔ value (2 ^ (3 + r)) (2 ^ r) (2 ^ r) = 2 * 2 ^ r

theorem num_mul_agree_of_scalingEmbed {o : Ordinal.{u}} {ho : Order.IsSuccPrelimit o} (z : Self ho)
    {m r n : ℕ} (hn : m + r = n + 1) (hE : ScalingEmbed m r) :
    ∀ k, 0 < k → k ≤ 2 ^ m →
      Agree (universeAlgebra ho) (gamma (universeAlgebra ho) z n)
        (num (universeAlgebra ho) (num (universeAlgebra ho) z (2 ^ r)) k)
        (num (universeAlgebra ho) z (k * 2 ^ r))

theorem shiftMatches4_iff_scalingEmbed_five {n : ℕ} (hn : 4 ≤ n)
    (hE4 : ScalingEmbed 4 (n - 4)) :
    (∀ k, 1 ≤ k → k ≤ 16 →
      iterApp (value (2 ^ (n + 1))) (2 ^ (n - 4)) k = k * 2 ^ (n - 4)) ↔
      ScalingEmbed 5 (n - 4)
```

## Scope Verdict

This settles the exact structural equivalence (`ScalingEmbed ↔ BlockShift ↔ IterAppLinear`), exact period scaling, automatic upper-half lift, universal projection-period bound, divisibility propagation, unconditional `A_1`/`A_2` scaling, single-entry `A_3` characterization, and strong-mover alignment / `ShiftMatches4` equivalence in full generality `[Lean]`, which settles only a structural part of Row 12 (`RECOVER`) and does **not** settle all-`n` `RECOVER` or prove `ScalingEmbed 3 (2t)` / `ScalingEmbed 5 (4t)` for all `t ≥ 1`.

## Key Results and Computational Boundary

- **Universal projection-period law**: `p_n(a) ≤ 2^(n - m) * p_m(a mod⁺ 2^m)` for all `m ≤ n` `[Lean]`. Consequently, any divisor `d ∣ 2^m` forced on all rows live at `2^k` in `A_m` propagates automatically to all rows live at `2^(k + r)` in `A_{m + r}` `[Lean]`, and `AllLiveMult m` automatically forces `NoLowLiveEven (m + 1)` `[Lean]` (generalizing the `m = 7 → 8` mechanism noted in `ROW-12-RECOVER.md` `[source]`).
- **Exact scaling isomorphism law**: The full `2^m × 2^m` scaling embedding `2^r · A_m ↪ A_{m+r}` is equivalent to the single-column `BlockShift` equation and to `IterAppLinear` `[Lean]`, preserves exact first-hit periods `p_{m+r}(a·2^r) = 2^r · p_m(a)` for `1 ≤ a < 2^m` `[Lean]`, and automatically lifts across the upper half `2^m ≤ a < 2^(m+1)` in `A_{m+1+r}` `[Lean]`.
- **Unconditional low-order scaling & strong-mover bridge**: `ScalingEmbed 1 r` and `ScalingEmbed 2 r` hold for all `r : ℕ` `[Lean]`; `ScalingEmbed 3 r` reduces to the single diagonal entry `2^r *_{3+r} 2^r = 2^(r+1)` `[Lean]`. Whenever `ScalingEmbed m r` holds at `m + r = n + 1`, the first `2^m` numerals of `num z (2^r)` agree with `num z (k * 2^r)` up to `γ_z(n)` for every strong mover `z` `[Lean]`, and `ShiftMatches4 n` is equivalent (given `ScalingEmbed 4 (n - 4)`) to `ScalingEmbed 5 (n - 4)` `[Lean]`.
- **Finite verification (`A_1`–`A_13`)**: Verified independently in Python and C (`/tmp/check_embed4.c`) up to `n = 13` `[computation]`: `ScalingEmbed 1 r` and `ScalingEmbed 2 r` hold for all `r`; `ScalingEmbed 3 r` and `ScalingEmbed 4 r` hold iff `2 ∣ r`; `ScalingEmbed m r` for `m ∈ {5, 6, 7, 8}` holds iff `4 ∣ r` (in particular `2^4 · A_5 ↪ A_9` and `2^8 · A_5 ↪ A_13`); `ScalingEmbed 9 4` fails in `A_13` (matching `p_9(1) = 16` `[source]` / `[computation]`).

## What Is Still Open

1. Proving `value (2^(3 + 2t)) (2^(2t)) (2^(2t)) = 2^(2t + 1)` (hence `ScalingEmbed 3 (2t)`) and `ScalingEmbed 4 (2t)` for all `t ≥ 1` `[conj]`.
2. Proving `ScalingEmbed 5 (4t)` (equivalently `ShiftMatches4 (4t + 4)`) for all `t ≥ 1`, and determining the general `2^k`-periodicity threshold where `ScalingEmbed m r` holds iff `p_m(1) ∣ 2^r` (or a related period condition) `[conj]`.
3. Closing lower-band atlas invariance below `γ_z(n - 3)` and full all-`n` `RECOVER` (Row 12) `[source]`.

## Axiom Audit (`#print axioms`)

Checked via `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverLaverScalingEmbed.lean` (exit code 0, zero warnings, zero `sorry`, zero `native_decide`, no `RoadFiniteProofOrder` import) `[Lean]`:

```text
'LogicUnity.CrossRepo.GeminiRecoverLaverScalingEmbed.period_le_two_pow_mul_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLaverScalingEmbed.divisibility_propagates_up' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLaverScalingEmbed.noLowLiveEven_of_allLiveMult' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLaverScalingEmbed.scalingEmbed_iff_blockShift' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLaverScalingEmbed.blockShift_iff_iterAppLinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLaverScalingEmbed.scalingEmbed_firstHit_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLaverScalingEmbed.blockShift_upper_half_of_scalingEmbed' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLaverScalingEmbed.scalingEmbed_succ_iff_lower_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLaverScalingEmbed.scalingEmbed_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLaverScalingEmbed.scalingEmbed_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLaverScalingEmbed.scalingEmbed_three_iff_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLaverScalingEmbed.num_mul_agree_of_scalingEmbed' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLaverScalingEmbed.shiftMatches4_iff_scalingEmbed_five' depends on axioms: [propext, Classical.choice, Quot.sound]
```
