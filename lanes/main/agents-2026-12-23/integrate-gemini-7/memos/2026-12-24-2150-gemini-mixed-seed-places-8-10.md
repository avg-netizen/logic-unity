# Memo: Row 11 (`BLOCKED-OPUS56.md`, `MIXED-MINIMA` Residual 2) — Algebraic Couplings of `Stride`/`Quad`/`Triple`, Unconditional Orbit-Chart Generation, Fixed-Stem Word-Monotonicity Criterion, and Places 8–10 Transport Obstructions

- **Date:** 2026-12-24
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-2150-gemini-mixed-seed-places-8-10.md`
- **Target:** Advance Row 11 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`MIXED-MINIMA` Residual 2, `BOGainLimit.gainLimit`, beyond `RoadMixedSeedCriterion`, `GeminiMixedMinimaResidual2`, and `GeminiSeedTransport`) across places 7–10.
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiMixedSeedPlaces.lean` (module `LogicUnity.CrossRepo.GeminiMixedSeedPlaces`), compiled cleanly (`RC=0`, zero errors, zero warnings) against the repo as it is via `/srv/vault/projects/gemini-mcp/bin/lean -j2`.

---

## Executive Summary & Honest Scope Statement

**Honest scope statement (weaker-than-it-looks check):**
- This work does **not** decide `∃ ys, Least BOGainLimit.gainLimit ys`, does **not** decide any of the five monotonicity statements of `RoadMixedSeedCriterion.seed_criterion`, and does **not** compute any open critical value (`v, w, x, y, z`).
- The fixed-stem criterion (`fixed_stem_least_iff`) characterizes pointwise minimality over charts starting with `[0, 1, 2, 4, 256]`; it is a **necessary** condition for `∃ ys, Least seed ys` (`least_implies_word_monotone`), not sufficient on its own without ruling out smaller entries arising from strictly larger stems (`m₀ > 0`, …, `m₄ > 256`).
- The unconditional orbit-chart theorem (`orbit_chart_of_quad`) requires a single `Quad 4 256 t s` witness `g` at a level `N` large enough that `g⁴(s) < N` (i.e., four further non-saturating iterates of `g` beyond `s`); it does not construct such a `g` from `Quad 4 256 t s` alone without `Leveled`.

**What is newly established (all 23 theorems Lean-checked, standard axioms only):**

1. **Unconditional 10-element orbit-chart generation from a single `Quad 4 256 t s` witness (no `Leveled`):**
   - From ANY witness `g` of `Quad 4 256 t s` at level `N` with `g⁴(s) < N` (where `g(k) = actN N g k`), the exact composites `W = g ∘ g` (via `exact_composite N g g`), `H = .dot W g`, `H' = .dot H H`, and `Z = H' ∘ H'` (via `exact_composite N H' H'`) unconditionally witness `Stride t s (g s)`, `Quad t s (g s) (g² s)`, and `Triple s (g² s) (g⁴ s)`, giving a complete 10-element admitted chart `Admitted seed [0, 1, 2, 4, 256, t, s, g s, g² s, g⁴ s]` without `Leveled` (`orbit_chart_of_quad`).
   - This yields **exact witness upper bounds** on places 8 and 9 of the greedy chart `Greedy v w x y z`: `x ≤ actN N g w` for any witness `g` of `Quad 4 256 v w` with `actN N g w < N` (`greedy_eight_le_actN_quad`), and `y ≤ actN N r w` for any witness `r` of `Stride v w x` with `actN N r w < N` (`greedy_nine_le_actN_stride`).
   - It also yields **unconditional orbit-refutation criteria** (without `Leveled`): if `∃ ys, Least seed ys`, then every witness `g` of `Quad 4 256 t s` at level `N > g⁴(s)` satisfies `v ≤ t ∧ w ≤ s ∧ x ≤ g(s) ∧ y ≤ g²(s) ∧ z ≤ g⁴(s)` (`orbit_chart_least_bounds`); beating `x`, `y`, or `z` at `g(s)`, `g²(s)`, or `g⁴(s)` refutes `∃ ys, Least seed ys` directly (`no_least_of_quad_orbit_{eight,nine,ten}`).

2. **Unconditional algebraic couplings of `Stride` and `Quad` (no `Leveled`):**
   - `stride_lt`: `Stride t s x` with `256 < t` automatically forces `t < s ∧ s < x`.
   - `stride_triple_four`: `Stride t s x` with `256 < t` forces `Triple 4 t x`.
   - `stride_quad_four`: any witness `r` of `Stride t s x` at level `N` with `actN N r x < N` witnesses `Quad 4 t x (actN N r x)`.
   - `stride_quad_nine`: given `Quad 4 256 t s` and a witness `r` of `Stride t s x` at level `N` with `actN N r s < N`, `.dot r g` witnesses `Quad t s x (actN N r s)` (strengthening `RoadMixedSeedCriterion.stride_triple` from `Triple t s x` to `Quad t s x (actN N r s)`).
   - `quad_double_orbit`: any witness `g` of `Quad 4 256 t s` at level `N` with `actN N g s < N` induces `Quad 256 t s (actN N g s)` via `.dot g g`.
   - `stride_transport`: covariant transport of `Stride t s x` under any word `f` fixing `4` and `256`.

3. **Fixed-stem word-monotonicity criterion & prefix-only refutations for places 7–10:**
   - `no_least_of_smaller_eight` and `no_least_of_smaller_nine` (under `Leveled`), and `no_least_of_smaller_ten` (unconditional): prefix-only sufficient refutations of `∃ ys, Least seed ys` at places 8, 9, and 10 without manually constructing the tail.
   - `fixed_stem_least_iff` (under `Leveled`): pointwise minimality of `[0, 1, 2, 4, 256, v, w, x, y, z]` over all admitted charts starting with `[0, 1, 2, 4, 256]` is equivalent to the four pure word-monotonicity laws `(M7)`–`(M10)`.
   - `least_implies_word_monotone` (under `Leveled`): `∃ ys, Least seed ys` implies all four laws `(M7)`–`(M10)`.

4. **Growth chain, fixed-seed transport obstructions at places 8–10, and general-stem decomposition:**
   - `greedy_chain_lt`: `4 < 256 < v < w < x < y < z` together with `2^(2^2059) ≤ v`, `tower (C2 8) ≤ w`, `tower (C2 16) ≤ x`, `tower (C2 32) ≤ y`, and `tower (C2 128) ≤ z`.
   - `fix_seed_cannot_beat_{eight,nine,ten}`: any word `f` fixing `256` (`256 < N`) satisfies `256 < sigN N f` and is inflationary (`k ≤ actN N f k`), so transporting any witness by a word fixing `(4, 256)` can never beat `x`, `y`, or `z` (extending `GeminiSeedTransport` from places 6–7 to places 8–10).
   - `general_admitted_implies`: every admitted 10-element chart `[m₀, ..., m₉]` of `seed` (regardless of stem) satisfies `Admitted BOPath.Above.Product.stem [m₀, m₁, m₂, m₃, m₄]`, `4 ≤ m₃`, `256 ≤ m₄`, strict ordering `m₃ < m₄ < ... < m₉`, `Quad m₃ m₄ m₅ m₆`, `Pass [m₃, m₄, m₅, m₆, m₇] 2`, `Quad m₅ m₆ m₇ m₈`, and `Pass [m₀, m₁, m₂, m₆, m₈, m₉] 3`.

---

## Graded Claim Table

| # | Theorem (`LogicUnity.CrossRepo.GeminiMixedSeedPlaces.*`) | Grade | Hypotheses |
|---|---|---|---|
| 1 | `stride_lt` | **Lean-checked** | None (unconditional) |
| 2 | `stride_triple_four` | **Lean-checked** | None |
| 3 | `stride_quad_four` | **Lean-checked** | None |
| 4 | `stride_quad_nine` | **Lean-checked** | None |
| 5 | `quad_double_orbit` | **Lean-checked** | None |
| 6 | `stride_transport` | **Lean-checked** | None |
| 7 | `orbit_chart_of_quad` | **Lean-checked** | None (`g⁴(s) < N`) |
| 8 | `greedy_eight_le_actN_quad` | **Lean-checked** | `Greedy v w x y z`, `g(w) < N` |
| 9 | `greedy_nine_le_actN_stride` | **Lean-checked** | `Greedy v w x y z`, `r(w) < N` |
| 10 | `orbit_chart_least_bounds` | **Lean-checked** | `Greedy`, `∃ ys, Least seed ys`, `g⁴(s) < N` |
| 11 | `no_least_of_quad_orbit_eight` | **Lean-checked** | `Greedy`, `g⁴(s) < N`, `g(s) < x` |
| 12 | `no_least_of_quad_orbit_nine` | **Lean-checked** | `Greedy`, `g⁴(s) < N`, `g²(s) < y` |
| 13 | `no_least_of_quad_orbit_ten` | **Lean-checked** | `Greedy`, `g⁴(s) < N`, `g⁴(s) < z` |
| 14 | `no_least_of_smaller_eight` | **Lean-checked** | `Leveled`, `Greedy` |
| 15 | `no_least_of_smaller_nine` | **Lean-checked** | `Leveled`, `Greedy` |
| 16 | `no_least_of_smaller_ten` | **Lean-checked** | `Greedy` (no `Leveled`) |
| 17 | `fixed_stem_least_iff` | **Lean-checked** | `Leveled`, `Greedy` |
| 18 | `least_implies_word_monotone` | **Lean-checked** | `Leveled`, `Greedy` |
| 19 | `greedy_chain_lt` | **Lean-checked** | `Greedy` |
| 20 | `fix_seed_cannot_beat_eight` | **Lean-checked** | None |
| 21 | `fix_seed_cannot_beat_nine` | **Lean-checked** | None |
| 22 | `fix_seed_cannot_beat_ten` | **Lean-checked** | None |
| 23 | `general_admitted_implies` | **Lean-checked** | None |

---

## Lean Compilation & Verbatim `#print axioms` Output

Command run:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiMixedSeedPlaces.lean
```

Exit status: `0` (zero errors, zero warnings).

Verbatim `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.stride_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.stride_triple_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.stride_quad_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.stride_quad_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.quad_double_orbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.stride_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.orbit_chart_of_quad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.greedy_eight_le_actN_quad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.greedy_nine_le_actN_stride' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.orbit_chart_least_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.no_least_of_quad_orbit_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.no_least_of_quad_orbit_nine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.no_least_of_quad_orbit_ten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.no_least_of_smaller_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.no_least_of_smaller_nine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.no_least_of_smaller_ten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.fixed_stem_least_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.least_implies_word_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.greedy_chain_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.fix_seed_cannot_beat_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.fix_seed_cannot_beat_nine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.fix_seed_cannot_beat_ten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedPlaces.general_admitted_implies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
