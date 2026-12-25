# Row 12 (`RECOVER`): General All-`(n, m)` Barrier-Band Reduction and Unconditional Stage-8 `[γ 4, o)` Invariance

**Module**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverBarrierBand.lean` (`LogicUnity.CrossRepo.GeminiRecoverBarrierBand`)  
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-0717-gemini-recover-barrier-band.md` (`Status: DONE`)

## Main Lean Statements [Lean]

```lean
-- General all-(n, m) barrier-band reduction (every m < n, all limit ranks o, o', all strong movers z, z'):
theorem bandAtlas_eq_of_atlas_eq {o o' : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {ho' : IsSuccPrelimit o'} (z : Self ho) (z' : Self ho') {n m : ℕ} (hmn : m < n)
    (hnonmult : ∀ a, 0 < a → a ≤ 2 ^ n → ¬(2 ^ m ∣ a) → value (2 ^ n) a (2 ^ m) = 2 ^ n)
    (hiter : ∀ j, 1 ≤ j → j < 2 ^ (n - m) →
      value (2 ^ (n + 1)) (j * 2 ^ m) (2 ^ m) = (j + 1) * 2 ^ m)
    (hatlas : Atlas (num (universeAlgebra ho) z (2 ^ m)) (n - m) =
      Atlas (num (universeAlgebra ho') z' (2 ^ m)) (n - m)) :
    BandAtlas z n m = BandAtlas z' n m

-- Automatic invariance whenever n - m ≤ 5 (via GeminiRecoverAtlasBridge.atlas_eq_through_five):
theorem bandAtlas_eq_of_le_five {o o' : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {ho' : IsSuccPrelimit o'} (z : Self ho) (z' : Self ho') {n m : ℕ}
    (hmn : m < n) (hk : n - m ≤ 5)
    (hnonmult : ∀ a, 0 < a → a ≤ 2 ^ n → ¬(2 ^ m ∣ a) → value (2 ^ n) a (2 ^ m) = 2 ^ n)
    (hiter : ∀ j, 1 ≤ j → j < 2 ^ (n - m) →
      value (2 ^ (n + 1)) (j * 2 ^ m) (2 ^ m) = (j + 1) * 2 ^ m) :
    BandAtlas z n m = BandAtlas z' n m

-- Unconditional stage-8 [γ 4, o) band-atlas invariance and separating-point upper bound:
theorem bandAtlas_eight_four_eq {o o' : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {ho' : IsSuccPrelimit o'} (z : Self ho) (z' : Self ho') :
    BandAtlas z 8 4 = BandAtlas z' 8 4

theorem separating_lt_gamma_four_stage_eight {o o' : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {ho' : IsSuccPrelimit o'} (z : Self ho) (z' : Self ho')
    {x : Set.Iio o} (hx : sig z 8 x ∉ Atlas z' 8) :
    x < gamma (universeAlgebra ho) z 4
```

## Scope Verdict
This settles **part of Row 12 (`RECOVER`)**: it proves the general all-`(n, m)` barrier-band reduction theorem reducing `[γ_z(m), o)` at stage `n` to the shifted stage-`(n - m)` atlas of `num z (2^m)` under the finite Laver-table barrier conditions (`hnonmult`, `hiter`), and discharges the barrier pair `(n, m) = (8, 4)` unconditionally by pure-kernel verification (`BandAtlas z 8 4 = BandAtlas z' 8 4`, forcing every stage-8 separating point below `γ_z(4)`), cutting one full critical band `[γ_z(4), γ_z(5))` below the even-`n` third-band bound `[γ_z(5), o)`.

## What Is Still Open
- For Row 12 (`RECOVER`) as a whole (`Atlas z n = Atlas z' n` for all `n`, or a separating mover pair): at stage `n = 8`, points strictly below `γ_z(4)` remain open; at stage `n = 7`, points below `γ_z(4)` remain open (with `[mu z, γ 2)` separately claimed).
- On the finite Laver-table side: proving `hnonmult` and `hiter` for an infinite family of wide barriers `(n, m)` with `n - m ≥ 4` (for example `m = 2^r` or `m = 4, 8, ...`) without finite table verification remains open. Note that `[computation]` confirms `(n, m)` satisfies both `hnonmult` and `hiter` at `(2,1), (3,2), (4,2), (4,3), (5,4), (6,4), (6,5), (7,4), (7,6), (8,4), (8,6), (8,7), (9,8)` for `n ≤ 9`, and fails at `(8, 3)` (`r = 7`).

## Supporting General Laws & Proof Architecture
1. **All-`(n, m)` finite Laver-table laws [Lean]**:
   - `value_top_block_shift`: unconditionally for every `m < n`, `value (2^(n+1)) (2^n - 2^m) (2^m) = 2^n` (proved from `firstHit_le_sub` and `AppDyadicCritical.period_next`).
   - `value_block_shift_of_nonmult`: for every `m < n`, `hnonmult` implies linear block shift `value (2^n) (j * 2^m) r = j * 2^m + r` for all `1 ≤ j * 2^m < 2^n` and `1 ≤ r ≤ 2^m`.
   - `value_half_row` and `value_upper_half`: for every `n`, `value (2^(n+1)) (2^n + a) b = 2^n + value (2^n) a ((b - 1) % 2^n + 1)` (`1 ≤ a < 2^n`, `1 ≤ b ≤ 2^(n+1)`), halving the `A_9` table certificate from 511 rows to rows `16..255`.
2. **All-`(n, m)` barrier-band reduction [Lean]**: Under `hnonmult` and `hiter`, every `x ≥ γ_z(m)` has `sig z n x = liftBandSig n m (sig (num z (2^m)) (n - m) x)`, where `isGeCrit` characterizes `x ≥ γ_g(0) = γ_z(m)` purely syntactically in `Signature (n - m)`. Combining with `GeminiRecoverAtlasBridge.atlas_eq_through_five` [source] yields `bandAtlas_eq_of_le_five`.
3. **Pure-kernel `A_8` / `A_9` verification [Lean]**: Compressed period-prefix radix trees `a8Tbl` (rows `1..255` of `A_8`, 2,681 entries) and `a9LowTbl` (rows `16..255` of `A_9`, 3,378 entries, coupled to `a8Tbl` via `value_upper_half` and `value_half_row`) are checked by `by decide` (no `native_decide`, no `sorry`) to prove `nonmult_dead_stage_8` and `iter_step_stage_8`.

## Verbatim `#print axioms` Output [Lean]
Checked with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverBarrierBand.lean` (exit code `0`, zero warnings):
```text
'LogicUnity.CrossRepo.GeminiRecoverBarrierBand.value_top_block_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBarrierBand.value_block_shift_of_nonmult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBarrierBand.value_upper_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBarrierBand.bandAtlas_eq_of_atlas_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBarrierBand.bandAtlas_eq_of_le_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBarrierBand.bandAtlas_eight_four_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBarrierBand.separating_lt_gamma_four_stage_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
