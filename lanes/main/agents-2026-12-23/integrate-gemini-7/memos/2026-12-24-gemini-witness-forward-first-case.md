# WITNESSES (F) First Case: Deciding `Force.short k` for `k = 0, 1, 2` and Raised `n = 4*d`

- **Date:** 2026-12-24
- **Claim:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1439-gemini-witness-forward-first-case.md` (BLOCKED-OPUS56 Row 27; part of Active target WITNESSES (F) / Rows 2 & 8)
- **Lean Deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardFirstCase.lean` (`LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase`)

## Summary of Results

We decide the finite triple test `Force.short k` (i.e., `Triple (tower k) (tower (k+1)) (tower (k+2))`, where `tower k = 2^(2^k)`) for the first three values `k = 0, 1, 2`, prove an all-`k ≥ 1` evaluation theorem for `pairWord 4 (tower (k+1))`, and establish the consequences for the raised family at `n = 4*d` (Row 27 / `check-witness-forward/NOTE.md` §6).

Surprisingly, `Force.short k` is **not monotone**:

| `k` | `tower k` | Triple `D ↦ D² ↦ D⁴` | `Force.short k` | `Force.start k` | Grade |
|---|---|---|---|---|---|
| `0` | `2` | `Triple 2 4 16` | `false` | `4` | **Lean-checked** (`not_triple_2_4_16`, `force_short_zero`, `force_start_zero`) |
| `1` | `4` | `Triple 4 16 256` | `true` (witnessed by `pairWord 4 16`, row `65520` in `A_257`) | `4` | **Lean-checked** (`triple_4_16_256`, `force_short_one`, `force_start_one`) |
| `2` | `16` | `Triple 16 256 65536` | `false` | `256` | **Lean-checked** (`not_triple_16_256_65536`, `force_short_two`, `force_start_two`) |
| `≥ 3` | `2^(2^k)` | `Triple (tower k) (tower (k+1)) (tower (k+2))` | *open* | *open* | **Conjecture** (see §4) |

## 1. Detailed Claims and Grades

1. **`k = 0` (`¬ Triple 2 4 16`, `Force.short 0 = false`, `Force.start 0 = 4`) — Lean-checked.**
   - Any witness `f` in `A_17` satisfies `evalL 17 f = evalL 16 f ≤ 65536` (`unchanged`), `4 ∣ x`, `¬ 8 ∣ x`, and `value 131072 x 16 ≠ 131072`. `Four.small_period` forces `x ≤ 16`, leaving `x ∈ {4, 12}`.
   - `x = 4` is refuted by projecting to `A_4`, where `Hit 4 8 3` (`hit_before`) cascades down to `Hit 4 7 2`, `Hit 4 6 2`, `Hit 4 5 2`, so `run_up_to` gives `Width.cell 4 4 4 = 8 ≠ 16`.
   - `x = 12` is refuted via `f · .gen` (`evalL 17 = 13`) and `(f · .gen) · .gen` (`evalL 17 = 14 = evalL 17 (shiftWord 13)`), where `Four.actions` and `actN_app` with `generator_small` force `actN 17 (f · .gen) 2 = 16`, hence `actN 17 f 4 = actN 17 (f · .gen) 4 = 17 ≠ 16`.

2. **All `k ≥ 1` (`pairWord_four_tower`) — Lean-checked.**
   - Let `q = tower (k + 1)` and `N = level q = q * q + 1 = tower (k + 2) + 1`. For every `k ≥ 1`,
     `sigN N (pairWord 4 q) = 4 ∧ actN N (pairWord 4 q) 4 = q ∧ actN N (pairWord 4 q) 16 = tower (k + 2)`.
   - Proof: downward induction on `j = 13, 12, …, 1` proves `Hit N (2^q - 16 + j) 4` (`hit_four_tail`) using `pair_square` at `j = 13`, gap avoidance (`unchanged`), `even_hit_eq` (two-line odd-period uniqueness), `actN_app` with `.gen`, and `Force.small` at `k`. Then `run_up_to` gives `Width.cell N (2^q - 16) 14 = 2^q - 2`, so `evalL N (.dot (pairWord 4 q) (pairWord 1 4)) = evalL N (pairWord 1 q)`, and `actN_app` yields `actN N (pairWord 4 q) 16 = tower (k + 2)`.
   - Specializing to `k = 1` (`q = 16`, `N = 257`) gives `Triple 4 16 256` (`triple_4_16_256`), `Force.short 1 = true`, and `Force.start 1 = 4`.

3. **`k = 2` (`¬ Triple 16 256 65536`, `Force.short 2 = false`, `Force.start 2 = 256`) — Lean-checked.**
   - Any witness `f` in `A_65537` has `x = evalL 65537 f ≤ 2^256` (`small_lift (returns_tower 3)` + `unchanged`).
   - Composing `h = .dot f (pairWord 1 16)` gives `sig = 1`, `act 1 = 256`, `act 256 = 65536`, so `small_lift` + `even_hit_eq` pin `evalL 65537 h = 2^256 - 2`, i.e., `Width.cell 65537 x (2^16 - 2) = 2^256 - 2`.
   - Projecting to level `257` and applying `small_lift (returns_tower 2)` to `x + j` (`0 < j < 2^16 - 2`) gives `Hit 257 (x + j) 16`, so `run_up_to` forces `Width.cell 257 x (2^16 - 2) = x + (2^16 - 2)`, pinning `x = 2^256 - 2^16`.
   - Strict monotonicity (`cell_strict_run`) on `[1, 2^16 - 2]` at level `65537` then forces `Width.cell 65537 (2^256 - 16) (2^256 - 2^16 + 1) = 2^256 - 15`.
   - Contradiction with `pairWord_four_tower (k := 2)`: `actN 65537 (pairWord 4 256) 16 = 65536` forces `Hit 65537 (2^256 - 16) 17` and `Width.cell 65537 (2^256 - 16) (2^16) = 2^65536`, so by `Hit.period`, `Width.cell 65537 (2^256 - 16) (2^256 - 2^16 + 1) = Width.cell 65537 (2^256 - 16) (2^16 + 1) > 2^65536 > 2^256 - 15`.
   - This settles the open question in `check-witness-forward/NOTE.md` §6 for `k = 2`.

4. **Consequences for the raised family at `n = 4*d` — Lean-checked.**
   - **`d = 2` (`Range q 2 8`, `8 ≤ q`, e.g. `q = 16`):** `Scale.triple` applied to `triple_4_16_256` yields `Fork q 2 8` (`fork_d2`) and `FirstFork q 2 (2^(q+8))` (`firstFork_d2`) unconditionally. Moreover, `Window q 2 8 i` holds for every `i < 2` (`window_d2_vacuous`).
   - **General `Range q d (4*d)` (`4*d ≤ q`, `i < d`, starting at `q = 32, d = 4, n = 16`):** Assuming `Leveled`, any bad `Slice q d (2^(q+4*d)) x` forces `Fork q d (4*d)`, `FirstFork q d (2^(q+4*d))`, and `Low q d (2^(q+4*d)) x` (`bad_at_four_forces_firstFork`), sharpening `window_four_iff` to a pure single-height `Slice`-vs-`Low` criterion (`window_four_iff_slice`).

## 2. Plain Statement of Limitations and What Remains Open

These results are narrower than a full resolution of Row 27 / `Window q d (4*d) i`:

1. **`d = 2` is vacuous for `Window`:** Although `fork_d2`, `firstFork_d2`, and `window_d2_vacuous` are unconditional and Lean-checked, `Window q 2 8 i` holds only because `Slice q 2 z x` already entails `Base q 2 1 x` (and hence `Base q 2 0 x`), so there are no bad `Slice` rows at `d = 2`. The smallest non-vacuous `Range` at `n = 4*d` is `q = 32, d = 4, n = 16` (with `i ∈ {2, 3}`).
2. **`Fork 32 4 16` itself is not yet decided:** `Force.short 2 = false` (`¬ Triple 16 256 65536`) rules out constructing `Fork 32 4 16 = Triple (2^36) (2^40) (2^48)` by scaling `Force.short 2` via `Scale.triple`, and shows that the unscaled `D ↦ D² ↦ D⁴` route fails already at `D = 16`. It does **not** refute `Fork 32 4 16` directly, because `Scale.triple` is a sufficient condition, not an equivalence (`2^36` is a `2^32`-raised copy, not `16`).
3. **`Window q d (4*d) i` for `d ≥ 4` remains open:** `window_four_iff_slice` reduces `Window q d (4*d) i` (under `Leveled`) to showing that no bad `Slice` at `2^(q+4*d)` can beat all good `Low` rows at `2^(q+4*d)`, and shows that the mere existence of a bad `Slice` forces `Fork q d (4*d)` and `FirstFork q d (2^(q+4*d))`. Proving either `¬ Fork q d (4*d)` or the existence of a strictly smaller good `Low` row for `d ≥ 4` remains open.
4. **`Force.short k` for `k ≥ 3` remains open (Conjecture):** We conjecture `Force.short k = false` for all `k ≥ 2`, since `pairWord_four_tower` already holds for all `k ≥ 1` and places a period-`2^17` obstacle at `2^(tower (k+1)) - 16`. Extending the `k = 2` refutation to `k ≥ 3` requires generalizing `small_lift` / `pairWord 1 (tower k)` at the higher tower step.

## 3. Lean Verification & `#print axioms` Output

Compiled cleanly against the repository as-is via:
`/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardFirstCase.lean`
(zero errors, zero `sorry`, zero `native_decide`; one harmless elaborator warning on `2 ^ 257` exceeding default `exponentiation.threshold 256`).

Verbatim `#print axioms` output:

```text
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.not_triple_2_4_16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.force_start_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.pairWord_four_tower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.triple_4_16_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.force_start_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.not_triple_16_256_65536' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.force_start_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.fork_d2' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.firstFork_d2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.window_d2_vacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.bad_at_four_forces_firstFork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase.window_four_iff_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
