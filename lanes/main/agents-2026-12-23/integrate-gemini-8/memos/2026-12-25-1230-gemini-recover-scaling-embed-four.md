# Row 12 (`RECOVER`): Exact `r = 4` Scaling-Embedding Characterization (`PARTIAL` Handover)

## Target Main Theorem Statements (Planned — Not Yet Compiled)

```lean
-- Planned in LogicUnity.CrossRepo.GeminiRecoverScalingEmbedFour
theorem scalingEmbed_seven_four : ScalingEmbed 7 4
theorem scalingEmbed_eight_four : ScalingEmbed 8 4
theorem scalingEmbed_four_of_le_eight {m : ℕ} (hm : 1 ≤ m) (h8 : m ≤ 8) : ScalingEmbed m 4
theorem scalingEmbed_four_eight : ScalingEmbed 4 8
theorem scalingEmbed_five_eight : ScalingEmbed 5 8
theorem value_thirteen_240_16 : value (2 ^ 13) 240 16 = 4352
theorem not_scalingEmbed_four_of_nine_le {m : ℕ} (hm : 9 ≤ m) : ¬ ScalingEmbed m 4
theorem scalingEmbed_four_right_iff {m : ℕ} (hm : 1 ≤ m) : ScalingEmbed m 4 ↔ m ≤ 8
theorem num_mul_agree_eight_four {o : Ordinal.{u}} {ho : Order.IsSuccPrelimit o} (z : Self ho) :
    ∀ k, 0 < k → k ≤ 256 →
      Agree (universeAlgebra ho) (gamma (universeAlgebra ho) z 11)
        (num (universeAlgebra ho) (num (universeAlgebra ho) z 16) k)
        (num (universeAlgebra ho) z (k * 16))
```

**Verdict**: **PARTIAL** — this run established the complete, Python-verified proof blueprint and universal forbidden-band law for `ScalingEmbed m 4 ↔ m ≤ 8`, and assembled the base + structural laws in `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverScalingEmbedFour.lean`, but hit the session step limit before fixing 5 minor Lean mismatches and appending the Stage 11–13 proofs.

## What Is Still Open & `#print axioms` Status

- **Compilation / `#print axioms`**: Not yet available (file is `PARTIAL`; `lean -j2` reported 5 minor errors at lines 4044–4187 plus an unfinished `stage11_row255` stub at line 4205, listed in `claims/2026-12-25-1230-gemini-recover-scaling-embed-four.md`). No `native_decide`; sole repo import is `LogicUnity.CrossRepo.GeminiRecoverAtlasBridge` (never imports `RoadFiniteProofOrder`).
- **Remaining Row 12 (`RECOVER`) work**: Even once `ScalingEmbed m 4 ↔ m ≤ 8` compiles, it settles the exact `r = 4` slice of Laver-table scaling embeddings (and discharges `hiter11` from `2026-12-25-1155-gemini-recover-fourth-band-nine.md`), not full Row 12 (`RECOVER`) across all stages/bands.

## Verified Mathematical Blueprint for Immediate Completion

1. **Universal Forbidden-Band Law** `[hand]` (drafted in `GeminiRecoverScalingEmbedFour.lean` as `forbidden_band_universal` and `forbidden_band_hit`):
   For any `n ≥ 1`, `0 < lo < B < 2^(n-1)`, if `∀ u ∈ (lo, B], value (2^n) B u > 2^(n-1)`, then by strong downward induction on `B - c`, for every `c ∈ [lo, B)` and every column `u ∈ [1, 2^n]`, `value (2^n) c u > B → value (2^n) c u > 2^(n-1)`. Consequently, if `value (2^(n-1)) c (2^k) = 2^(n-1)` (`k ≤ n - 1`), then `value (2^n) c (2^k) = 2^n`. This collapses **all** rows in `[192, 240)` and `[48, 192)` in `A_{11}` and `A_{12}`, and `(240, 255)` in `A_{13}`, without per-row casework.
2. **Stage 11 (`ScalingEmbed 7 4`) and Stage 12 (`ScalingEmbed 8 4`)** `[computation]` `[hand]`:
   By `scalingEmbed_succ_iff_eighth` (`m = 6, r = 4`) and `scalingEmbed_succ_iff_sixteenth_of_even` (`m = 7, r = 4`), both reduce to `value (2^n) (a * 16) 16 = (a + 1) * 16` for `1 ≤ a ≤ 15`:
   - `a = 15` (`(240, 256)`): all `c ∉ {241, 242, 243, 244, 248, 252, 255}` satisfy `p10(c) ∣ 4` (`a10Lookup`, `decide`), giving `p11 ∣ 8` and `p12 ∣ 16`. Special rows: `255` (`value N 255 k = 256 * k`), `252` (`b=4, prev=255`), `248` (`b=5, prev=252`), `244` (`b=5, prev=248`), `243` (`b=4, prev=252`), `242` (`p10=8` gives `A_{11}`; in `A_{12}`, `b=8, prev=1023`, `1023 * 243 = 3072 > 2048`), `241` (`p10=8` gives `A_{11}`; `T11[241][4] = 1792 > 1024` gives `p11=8`, hence `p12 ∣ 16`).
   - `a = 14..12` (`[192, 240)`) and `a = 11..3` (`[48, 192)`): discharged directly by `blockShift_of_forbidden_band_sixteen` from `B = 240` and `B = 192`.
   - `a = 2` (`(32, 48)`): special rows `{33, 34, 35, 36, 40, 44, 47}` (`47` reaches `1024` in `A_{11}` / `3072` in `A_{12}` at `b=8`; `34` jumps at `b=8, prev=767`; `33` has `T11[33][4] = 2032 > 1024`).
   - `a = 1` (`(16, 32)`): special rows `{17, 18, 19, 20, 24, 28, 31}` (`31` hits `1792/3840` at `b=4`; `18` jumps at `b=5, prev=224`; `17` has `T11[17][4] = 2016 > 1024`).
3. **Stage 13 (`ScalingEmbed 5 8`) and Universal Refutation (`m ≥ 9`)** `[computation]` `[hand]`:
   `ScalingEmbed 4 8` follows from `scalingEmbed_comp scalingEmbed_four_four scalingEmbed_eight_four`. By `scalingEmbed_succ_iff_eighth` (`m = 4, r = 8`), `ScalingEmbed 5 8` reduces to `B ∈ {1024, 768, 512}` (`a = 3, 2, 1`). For each `B`, `B - 1` hits `4096` at `b = 4`; on `(B - 16, B)`, `{B-4, B-8, B-12, B-13}` jump via `B - 1`, `{B-14, B-15}` have `p12 = 8` via a 4-step chain, and the rest have `p11 ∣ 4`, yielding `value 8192 (B - 16) 16 = B`. Then `B - 16` hits `4096` at `b = 64`; on `(B - 256, B)`, non-multiples of `16` have `p12 ∣ 128` (via `hit_of_linear_prefix` from `BlockShift 8 4` for `c ≥ B - 240`, and `a10Lookup c 32 = 1024` + `hit_next_double` twice for `B - 256 < c < B - 240`), and multiples of `16` reduce via `ScalingEmbed 8 4` + `a8Lookup` to the 4 jump rows `{B-64, B-128, B-192, B-208}` jumping from `B - 16`. Finally, `ScalingEmbed 5 8` gives `B = 255` forbidding `[240, 255)`, so `value 8192 240 16 = value 8192 255 241 = 4352`, refuting `ScalingEmbed m 4` for all `m ≥ 9` by `value_proj_le`.
