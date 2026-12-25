# Memo: WITNESSES (F) — Two-Step Scale Exclusion Closes the Entire `4d ≤ n < 8d` Raised-Family Band at `d = 4` (and Under Any Lower `Fork q d (4d)`)

- **Date**: 2026-12-24 (21:42–21:49 CST)
- **Target**: Active target #2 **`WITNESSES (F)`** (Rows 2, 8, 27 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md`)
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-2142-gemini-witness-forward-five-d.md`
- **Lean file**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardFiveD.lean` (module `LogicUnity.CrossRepo.GeminiWitnessForwardFiveD`, compiles directly against the current repository with zero inbox dependencies)

---

## 1. Executive Summary & Epistemic Grading

Our initial claim aimed to push the raised-family fork exclusion past the `n = 4d` endpoint (`n = 16` at `d = 4`, established in Dot's `2026-12-24-2133` and `2026-12-24-2136` inbox memos) to `4d ≤ n < 5d` (`n < 20` at `d = 4`) and test how far past `5d` the transport + scale-motion method reaches. It reaches all the way to **`8d`** (`n < 32` at `d = 4`) — the exact upper ceiling of `Range.no_fork` (`RealizeCompletionRaisedNecessary.lean`).

Every mathematical claim below is explicitly graded:

1. **Two-step scale-motion lower bound (`two_step_scale_bound`)** — **Lean-checked**.
   For any `d = 2^k`, `0 < c ≤ d`, `4 * d ∣ q`, and `z > 2^(q + 4*d)`:
   `Triple (2^(q + c)) (2^(q + 4*d)) z → 2^(q + 20*d - 4*c) ≤ z`.
2. **Transported lower-source bound (`transport_lower_source_bound`)** — **Lean-checked**.
   Under the same hypotheses, if `Triple (2^(q + c)) (2^(q + 2*d)) (2^(q + 4*d))` and `Triple (2^(q + 2*d)) (2^(q + 4*d)) z` (`z > 2^(q + 4*d)`), then `2^(q + 20*d - 4*c) ≤ z`.
3. **General adjacent-fork band exclusion (`adjacent_fork_triple_bound`, `no_fork_below_eight_of_lower_fork`, `firstFork_ge_eight_of_lower_fork`)** — **Lean-checked**.
   Setting `c = d` gives `20*d - 4*d = 16*d = 8 * (2*d)`. Hence whenever `d = 2^k`, `4 * d ∣ q`, and `Fork q d (4*d)` holds:
   - Every `Triple (2^(q + 2*d)) (2^(q + 4*d)) z` with `2^(q + 4*d) < z` satisfies `2^(q + 8 * (2*d)) ≤ z`.
   - `¬ Fork q (2*d) n` for **every** `n < 8 * (2*d)`.
   - `FirstFork q (2*d) z₀ → 2^(q + 8 * (2*d)) ≤ z₀`.
4. **Consecutive-band dichotomy under `Leveled` (`every_below_eight_of_lower_fork`, `consecutive_every_band`)** — **Lean-checked**.
   Under `H : Leveled`, for any `Range q d (4*d)`: either `Every H q d (4*d)` holds, or `Every H q (2*d) n` holds for the **entire** band `n < 8 * (2*d)` (whenever `Range q (2*d) n`).
5. **Unconditional `q = 0` bound (`triple_16_256_ge_pow32`, `not_triple_16_256_65536'`)** — **Lean-checked**.
   Every `Triple 16 256 z` with `256 < z` satisfies `2^32 ≤ z` (in particular `¬ Triple 16 256 65536`, `¬ Triple 16 256 (2^n)` for all `n < 32`).
6. **Unconditional `d = 4` full-band closure (`fork_d2_of_dvd`, `d4_triple_ge_32`, `no_fork_d4_lt_32`, `firstFork_d4_ge_32`, `every_d4_lt_32`)** — **Lean-checked**.
   Using `triple_4_16_256` from the repo (`GeminiWitnessForwardFirstCase.lean`) and `Scale.triple` (`RealizeTapePointwiseBridge.lean`), for every `q` with `8 ∣ q`:
   - `Triple (2^(q + 4)) (2^(q + 8)) z` (`z > 2^(q + 8)`) implies `2^(q + 32) ≤ z`.
   - `¬ Fork q 4 n` for **all** `n < 32` (`n = 16, 17, ..., 31`, plus the earlier `n < 16` band).
   - `FirstFork q 4 z₀ → 2^(q + 32) ≤ z₀`.
   - Under `H : Leveled`, `Every H q 4 n` holds for **every** `Range q 4 n` with `n < 32`.

---

## 2. Plain Statement of Limitations (What Is NOT Settled)

This result is **strictly narrower than global `WITNESSES (F)`**:
- **Conditional on `Leveled` for `Every`**: All `Triple`, `¬ Fork`, and `FirstFork` bounds (`two_step_scale_bound`, `adjacent_fork_triple_bound`, `no_fork_below_eight_of_lower_fork`, `triple_16_256_ge_pow32`, `d4_triple_ge_32`, `no_fork_d4_lt_32`, `firstFork_d4_ge_32`) are **unconditional** (do not assume `Leveled`). The `Every H q d n` conclusions (`every_below_eight_of_lower_fork`, `consecutive_every_band`, `every_d4_lt_32`) are **conditional on `H : Leveled`**, via `Range.no_fork`.
- **Ceiling at `n < 8*d`**: `Range.no_fork` itself has the hypothesis `u : n < 8 * d`, so at `d = 4` the entire `Range.no_fork` regime (`n < 32`) is now closed. Values `n ≥ 32` at `d = 4` (e.g., whether `Fork q 4 32` holds or fails, and whether `Every H q 4 n` holds for `n ≥ 32`) are **not** settled here.
- **Higher `d` (`d ≥ 8`)**: For `d ≥ 8`, `no_fork_below_eight_of_lower_fork` is conditional on `Fork q (d/2) (2*d)` (for `d = 8`, conditional on `Fork q 4 16`, which is **false** by `no_fork_d4_lt_32`!). Thus the two-step lower-fork trigger does not automatically iterate from `d = 4` to `d = 8`; settling `d = 8` requires a separate mechanism (or a non-adjacent / higher-`n` witness at `d = 4`).
- **Scope**: Only the raised family (`Every H q d n`) is addressed; tapes outside the raised family and the full `WITNESSES (F)` target remain open.

---

## 3. Proof Mechanism (Why `20d - 4c` Works)

The key observation is that a single `Scale.tripling` call (`RealizeTapePointwiseGeometric.lean`) only extracts `3*x ≤ 2*c + y` (which on `Triple (2^(q+c)) (2^(q+4d)) z` gives `y ≥ 12d - 2c`, or `10d` at `c = d`, i.e., `5 * (2d)`). However, `Scale.tripling` uses only a **single** `Scale.motion` at scale `2d`. Because `4*d ∣ q`, we have **both** `Scale q (2*d)` **and** `Scale q (4*d)` available on the same transported witness `f` of `Triple (2^(q + c)) (2^(q + 4*d)) z` (where `f(2^(q+c)) = 2^(q+4d)` and `f(2^(q+4d)) = z < N`):

1. **Step 1 (`Scale q (2*d)` motion `g₁`, `F₁ = .dot f g₁`)**:
   - `g₁(2^q) = 2^(q+d)` and `g₁(2^(q+c)) = 2^(q+c+d)` (since `c ≤ d`).
   - By `growth_across` on `f` from `q + c` to `q + d`: `f(2^(q+d)) ≥ 2^(q + 4d + (d - c)) = 2^(q + 5d - c)`.
   - Thus `F₁(2^q) = f(2^(q+d)) ≥ 2^(q + 5d - c)` and `F₁(2^(q+4d)) = F₁(f(2^(q+c))) = f(g₁(2^(q+c))) = f(2^(q+c+d)) < z < N`.
   - Applying `growth_across` to `F₁` from `q` to `q + 4d` yields `f(2^(q+c+d)) ≥ 2^(q + 9d - c)`.
   - Applying `growth_across` to `f` from `q + c + d` to `q + 2d` yields:
     $$f(2^{q + 2d}) \ge 2^{q + 10d - 2c}.$$

2. **Step 2 (`Scale q (4*d)` motion `g₂`, `F₂ = .dot f g₂`)**:
   - `g₂(2^q) = 2^(q+2d)` and `g₂(2^(q+2d)) = 2^(q+4d)`.
   - Therefore `F₂(2^q) = f(2^(q+2d)) ≥ 2^(q + 10d - 2c)` and `F₂(f(2^(q+2d))) = f(g₂(2^(q+2d))) = f(2^(q+4d)) = z < N`.
   - By monotonicity (`actN_mono`), `F₂(2^(q + 10d - 2c)) ≤ F₂(f(2^(q+2d))) = z < N`.
   - Applying `growth_across` to `F₂` from `q` to `q + 10d - 2c` yields:
     $$z \ge 2^{(q + 10d - 2c) + (10d - 2c)} = 2^{q + 20d - 4c}.$$

At `c = d`, `20d - 4d = 16d = 8 * (2d)`. No additional `Scale` divisibility beyond `4 * d ∣ q` is needed, and `4 * d ∣ q` is already guaranteed by `Range q (2*d) n` (since `h.wide : 2*d + 2*d ≤ q` and `q`, `d` are powers of `2`).

---

## 4. Verification & `#print axioms` Output

Compiled directly against `/srv/vault/projects/logic-unity` using:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardFiveD.lean
```

Exit status: `0` (zero errors, zero warnings, zero `sorry`, zero `native_decide`). Exact verbatim `#print axioms` output:

```text
'LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.two_step_scale_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.transport_lower_source_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.adjacent_fork_triple_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.no_fork_below_eight_of_lower_fork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.firstFork_ge_eight_of_lower_fork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.every_below_eight_of_lower_fork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.consecutive_every_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.triple_16_256_ge_pow32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.d4_triple_ge_32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.no_fork_d4_lt_32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.firstFork_d4_ge_32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.every_d4_lt_32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
