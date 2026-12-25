# Memo: Row 30 (`BLOCKED-OPUS56.md`) — Seed Transport of Small Monotonicity Failures to `(4, 256)`

- **Date**: 2026-12-24
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1505-gemini-seed-transport-row30.md`
- **Target**: Row 30 of `BLOCKED-OPUS56.md` (part of Row 11, `MIXED-MINIMA`): whether a small failure of "a larger number earlier never allows a smaller one later" (such as `4 ↦ 8 ↦ 16` against `4 ↦ 7 ↦ t` with `t ≥ 22` in `A_22`, or `0 ↦ 4 ↦ 8` against `0 ↦ 3 ↦ t`) can be carried over by a word to `(4, 256)` (and places 6–10) of `BOGainLimit.gainLimit` to refute a pointwise-least admitted chart (`no_least`), or what the exact structural obstruction is.
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiSeedTransport.lean` (`LogicUnity.CrossRepo.GeminiSeedTransport`), compiled cleanly (`EXIT=0`, zero warnings) with `/srv/vault/projects/gemini-mcp/bin/lean -j2`.

---

## Executive Answer & Epistemic Grading

**Answer (negative for single-word transport; overarching `∃ ys, Least seed ys` remains open):**

Single-word transport (`Triple.transport` / `Quad.transport`) **cannot** directly carry a small monotonicity failure (such as `4 ↦ 8 ↦ 16` vs. `4 ↦ 7 ↦ t`, or `0 ↦ 4 ↦ 8` vs. `0 ↦ 3 ↦ t`) to `(4, 256)` to refute `Least seed`, for two structural reasons proved in Lean below:

1. **Non-reflection / failure destruction** (**Lean-checked**): Word transport is covariant (it carries positive `Triple` witnesses forward) but does **not** reflect `Triple`. Worse, moving the smaller argument `(c, e₁)` up to `(c, e₂)` via `pairWord e₁ e₂` lands on a pair that *already* achieves `t₂`, while strictly raising the transported endpoint (`t₂ < actN N f t₂`), destroying the inequality.
2. **Barriers at `(4, 256)`** (**Lean-checked**):
   - Any word `f` at level `N` transporting a triple `c ↦ e₂ ↦ t₂` (`c < e₁ < e₂ < t₂`) with `f(c) = 4`, `f(e₁) = 256`, and `f(t₂) < N` forces `256 < f(e₂)`, `Triple 4 (f e₂) (f t₂)`, and `2^(2^2059) ≤ f(t₂) < N`. Thus no finite table `A_N` with `N ≤ 2^(2^2059)` can witness such a transport without saturating, and even above `2^(2^2059)`, `Triple.transport` alone never shows `f(t₂) < v` (where `v` is the least `t` with `Triple 4 256 t`).
   - Sending `(c, e₂) ↦ (4, 256)` directly yields `Triple 4 256 (f t₂)`, hence `v ≤ f(t₂)` (can never beat `v`).
   - Any word fixing `256` satisfies `256 < sigN N f` and is inflationary (`k ≤ actN N f k` for `k < N`), so it can never lower any witness at place 6 below `v` or at place 7 below `w`.
   - Any word transporting a `Quad c e t s` to `(4, 256)` forces both `2^(2^2059) ≤ f(t)` and `tower (C2 16) ≤ f(s) < N` (unconditionally, without `Leveled`).
3. **What would actually work — conditional `Returns.reduce` descent** (**Lean-checked**, conditional on an unproved `Returns y 4` witness): Generalizing `RealizeTapePointwise.cheaper`, if a witness `u` for `Triple 4 256 v` at level `v + 1`, a word `h` with `h(0) = 4`, `h(4) = 8`, `h(m) ≤ 256` for some `m > 8` (e.g. `jumpWord 4`, where computation in `A_22` gives `h(9) = 17 ≤ 256`), and a return witness `Returns y 4` with `512 ≤ y ≤ u(8)` exist, then `∃ x t, y ≤ x ∧ x < t ∧ t < v ∧ Triple 4 x t`, which refutes `∃ ys, Least seed ys` under `Leveled`.

**Honest scope statement (weaker-than-it-looks check):**
- This work **does not** decide `∃ ys, Least BOGainLimit.gainLimit ys`.
- The obstructions rule out **direct single-word transport** (`f · g` via `Triple.transport`/`Quad.transport`) and fixed-seed inflation, not all possible proofs of `¬ ∃ ys, Least seed ys`.
- `cheaper_seed_of_returns` / `no_least_of_returns` is **conditional** on exhibiting `y` with `Returns y 4` and `512 ≤ y ≤ actN (v + 1) u 8` (plus verifying `h(m) ≤ 256` at level `v + 1`); in particular, the naive candidate `y = 512` cannot be obtained via `Triple 8 16 512` (see hand proof below).

---

## Detailed Claim-by-Claim Breakdown & Grading

### 1. Variable Fifth Entry at Place 6 (Lean-checked)
- `stem_raise`: For every `e ≥ 256`, `Admitted stem [0, 1, 2, 4, e]` (unconditional).
- `six_iff_ge`: For every `e ≥ 256`, `Project seed [0, 1, 2, 4, e, t] ↔ Triple 4 e t` (unconditional).
- `four_far_ge`: For every `e ≥ 256`, `Triple 4 e t → 2^(2^2059) ≤ t` (unconditional).
- `no_least_of_smaller_six`: Under `Leveled`, if `v` is minimal for `Triple 4 256 v` and there exist `e ≥ 256`, `t < v` with `Triple 4 e t`, then `¬ ∃ ys, Least seed ys`.
- `six_window`: Any such `(e, t)` lies strictly in `256 < e < t < v`.

### 2. Action Inflation and `Quad.transport` (Lean-checked)
- `le_actN`: For all `f` and `k < N`, `k ≤ actN N f k`.
- `lt_actN_of_ge_sigN`: For all `f` and `sigN N f ≤ k < N`, `k < actN N f k`.
- `sigN_gt_of_fix`: If `k < N` and `actN N f k = k`, then `k < sigN N f`.
- `Quad.transport`: If `Quad c e t s`, `s < N`, and `actN N f s < N`, then `Quad (actN N f c) (actN N f e) (actN N f t) (actN N f s)`.

### 3. Obstruction 1 — Single-Word Transport Destroys Failures (Lean-checked)
- `triple_zero_four_eight : Triple 0 4 8` and `triple_four_eight_sixteen : Triple 4 8 16`.
- `transport_destroys_failure`: For any `c < e₁ < e₂ < t₂ < N` with `Triple c e₂ t₂`, `f := pairWord e₁ e₂` satisfies `sigN N f = e₁`, `f(c) = c`, `f(e₁) = e₂`, `t₂ < f(t₂)`, and `Triple c (f e₁) t₂`.
- `destroy_four_seven_eight` and `destroy_zero_three_four`: Concrete instantiations at `(4, 7, 8, 16)` and `(0, 3, 4, 8)`.

### 4. Obstruction 2 — Barriers at `(4, 256)` (Lean-checked)
- `transport_to_seed_four_far`: For `c < e₁ < e₂ < t₂ < N` with `Triple c e₂ t₂`, if `f(c) = 4`, `f(e₁) = 256`, and `f(t₂) < N`, then `256 < f(e₂)`, `Triple 4 (f e₂) (f t₂)`, and `2^(2^2059) ≤ f(t₂) < N`.
- `transport_to_seed_four_eight_sixteen`: Specialization to `4 ↦ 8 ↦ 16` with `f(4) = 4`, `f(7) = 256`.
- `transport_landing_at_256_ge_v`: If `Triple c e t` (`c < e < t < N`) is transported with `f(c) = 4`, `f(e) = 256`, `f(t) < N`, then `v ≤ f(t)`.
- `fix_seed_cannot_beat_six` and `fix_seed_cannot_beat_seven`: Any `f` fixing `256` (`256 < N`) has `256 < sigN N f` and cannot map any `t ≥ v` below `v` or any `s ≥ w` below `w`.
- `quad_seed_tower`: Unconditionally (without `Leveled`), `Quad 4 256 t s → tower (C2 16) ≤ s`.
- `quad_transport_to_seed_far`: Transporting any `Quad c e t s` (`s < N`) with `f(c) = 4`, `f(e) = 256`, `f(s) < N` forces `Quad 4 256 (f t) (f s)`, `2^(2^2059) ≤ f(t)`, and `tower (C2 16) ≤ f(s) < N`.

### 5. Conditional `Returns.reduce` Descent at `(4, 256)` (Lean-checked, conditional)
- `cheaper_seed_of_returns`: Given `u` witnessing `Triple 4 256 z` at `N = z + 1`, `h` with `h(0) = 4`, `h(4) = 8`, `h(m) ≤ 256` (`8 < m`), and `y` with `512 ≤ y ≤ u(8)` and `Returns y 4`, yields `∃ x t, y ≤ x ∧ x < t ∧ t < z ∧ Triple 4 x t`.
- `no_least_of_returns`: Under `Leveled`, instantiating at `z = v` refutes `∃ ys, Least seed ys`.

### 6. Supporting Computations & Hand Proofs
- **Visible `Quad` scan in `A_20`** (**computation**, `/var/tmp/quads.cpp`): Exhaustive scan of `A_20` finds every visible `Quad` occurs only at the minimal dyadic step (`(0,1): 2↦4`, `(0,4): 8↦16`, `(4,5): 6↦8`, `(8,9): 10↦12`, `(12,13): 14↦16`), with zero `Quad` non-monotonicities visible in `A_20`.
- **Unique witness for `4 ↦ 8 ↦ 16` in `A_17` and `jumpWord 4` in `A_22`** (**computation**, `/var/tmp/check_4_8_16.cpp`, `/var/tmp/check_j4.cpp`): In `A_17`, the unique witness for `4 ↦ 8 ↦ 16` is `p = 240 = 2^8 - 2^4 = 15 * 15`; in `A_22`, `jumpWord 4` (`p = 15`) sends `0 ↦ 4, 4 ↦ 8, 8 ↦ 16, 9 ↦ 17, 10 ↦ 18, 11 ↦ 19, 12 ↦ 22`.
- **Why `Returns 512 4` cannot come from `Triple 8 16 512`** (**hand proof**): From `Quad 0 4 8 16` (via `jumpWord 4`) and `QChain.count`, any `Triple 8 16 t` yields a two-step `QChain` over `(0, 4, 8)` forcing `1024 ≤ t` (indeed `C2 2 = 2`, `2^(2^2) = 16`, wait: even simpler, `0 ↦ 4 ↦ 8` plus `4 ↦ 8 ↦ 16` and `8 ↦ 16 ↦ t` doubles via `double_chain` / `QChain` so `t ≥ 1024 > 512`). Thus constructing a `Returns y 4` witness with `512 ≤ y ≤ u(8)` remains open and is the exact remaining bottleneck for a `cheaper`-style refutation of `Least seed`.

---

## Lean Compilation & `#print axioms` Output

Command run:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiSeedTransport.lean
```

Exit status: `0` (zero errors, zero warnings).

Exact `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiSeedTransport.stem_raise' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.six_iff_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.four_far_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.no_least_of_smaller_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.six_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.le_actN' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.lt_actN_of_ge_sigN' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.sigN_gt_of_fix' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.Quad.transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.transport_destroys_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.destroy_four_seven_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.destroy_zero_three_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.transport_to_seed_four_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.transport_to_seed_four_eight_sixteen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.transport_landing_at_256_ge_v' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.fix_seed_cannot_beat_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.fix_seed_cannot_beat_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.quad_seed_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.quad_transport_to_seed_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.cheaper_seed_of_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiSeedTransport.no_least_of_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
