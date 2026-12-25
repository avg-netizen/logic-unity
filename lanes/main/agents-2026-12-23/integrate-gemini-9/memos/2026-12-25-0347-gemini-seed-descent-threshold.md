# Row 11 / Row 30 (`MIXED-MINIMA`): Exact Square-Crossing Law for `Returns` and Sharp `b = 16` Threshold on `Returns`-Descent

**Status: DONE** — `/srv/vault/_Inbox/gemini/logic-unity/GeminiMixedDescentThreshold.lean` (`LogicUnity.CrossRepo.GeminiMixedDescentThreshold`) compiles cleanly under `/srv/vault/projects/gemini-mcp/bin/lean -j2` (`EXIT=0`, no `sorry`, no `native_decide`, no `RoadFiniteProofOrder`).

## Exact Lean Statements (all hypotheses, unconditional — no `Leveled`)

```lean
theorem triple_strict_square_barrier {n i j y : ℕ} (hq : Returns (2 ^ n) 1)
    (hi0 : 0 < i) (hiq : i < 2 ^ n) (hqj : 2 ^ n < j) (htr : Triple i j y) :
    2 ^ n * 2 ^ n < y

theorem Returns.square_exact_crossing {n c : ℕ} (hq : Returns (2 ^ n) 1)
    (hc0 : 0 < c) (hcq : c < 2 ^ n) (hret : Returns (2 ^ n * 2 ^ n) c) :
    ∃ i, c ≤ i ∧ i < 2 ^ n ∧ Triple i (2 ^ n) (2 ^ n * 2 ^ n)

theorem returns_65536_four_requires_triple_at_256 (h : Returns 65536 4) :
    ∃ i, 4 < i ∧ i < 256 ∧ Triple i 256 65536

theorem returns_16_two_requires_triple_3_4_16 (h : Returns 16 2) :
    Triple 3 4 16

theorem triple_witness_act_ge_sq {n c e q z : ℕ} {u : LTerm}
    (he : e = 2 ^ n) (hret_e : Returns e 1) (hc1 : 1 < c) (hce : c < e)
    (hqe : q < e) (hz : e < z) (htr1 : Triple 1 c q)
    (su : sigN (z + 1) u = c) (uc : actN (z + 1) u c = e) (ue : actN (z + 1) u e = z) :
    e * e ≤ actN (z + 1) u q

theorem triple_seed_act_16_ge_65536 {z : ℕ} {u : LTerm}
    (hz : 256 < z) (su : sigN (z + 1) u = 4) (u4 : actN (z + 1) u 4 = 256)
    (u256 : actN (z + 1) u 256 = z) :
    65536 ≤ actN (z + 1) u 16

theorem no_descent_word_ge_q {N n c b m : ℕ} {h : LTerm}
    (hq : Returns (2 ^ n) 1) (hc0 : 0 < c) (hcq : c < 2 ^ n) (hqb : 2 ^ n ≤ b)
    (hN : 2 ^ n * 2 ^ n < N) (h0 : actN N h 0 = c) (hc : actN N h c = b) (hbm : b < m) :
    2 ^ n * 2 ^ n < actN N h m

theorem no_descent_word_ge_16 {N b m : ℕ} {h : LTerm}
    (hN : 256 < N) (hb : 16 ≤ b)
    (h0 : actN N h 0 = 4) (h4 : actN N h 4 = b) (hbm : b < m) :
    ¬ actN N h m ≤ 256
```

## Verdict
This settles the claimed narrow two-part question completely (both answers are **NO**, proved unconditionally as general laws in Lean), while settling only one structural obstruction on the `Returns`-descent route to Row 11 / Row 30 (`MIXED-MINIMA`) and leaving the overarching `Least BOGainLimit.gainLimit` existence question open.

## Key Results & Mechanism
1. **Exact square-crossing law** `[Lean]`: Using `Slide.zero (2 ^ n) |>.square` and strict monotonicity on active entries (`actN_strict_active`), any `Triple i j y` with `0 < i < 2 ^ n < j` and `Returns (2 ^ n) 1` satisfies `2 ^ n * 2 ^ n < y` (`triple_strict_square_barrier`). By induction on `Returns`, any chain witnessing `Returns (2 ^ n * 2 ^ n) c` (`0 < c < 2 ^ n`) must cross `2 ^ n` via an exact triple `Triple i (2 ^ n) (2 ^ n * 2 ^ n)` with `c ≤ i < 2 ^ n` (`Returns.square_exact_crossing`).
2. **Consequences for `Returns 65536 4` and `Returns 16 2`** `[Lean]`: Specializing to `n = 8, c = 4` (with `four_far_ge` excluding `i = 4` since `2 ^ (2 ^ 2059) > 65536`) yields `Returns 65536 4 → ∃ i, 4 < i ∧ i < 256 ∧ Triple i 256 65536`. Specializing to `n = 2, c = 2` (with `triple_two_four_ge_256` from `RoadStem256.stem_least` excluding `i = 2`) yields `Returns 16 2 → Triple 3 4 16`. Auxiliary finite-table check (`triples.cpp 17`) reports `c=3: 4->>=17`, showing `Triple 3 4 16` fails in `A_17` `[computation]`.
3. **Sharp `b = 16` threshold on `Returns`-descent for the seed** `[Lean]`: In `GeminiSeedTransport.no_least_of_returns`, refuting `Least BOGainLimit.gainLimit` requires `512 ≤ y ≤ actN (v + 1) u 8` with `Returns y 4` (hence `65536 ≤ y` by `GeminiMixedReturnsBarrier` `[source]`) and a descent word `h` with `h(0) = 4, h(4) = 8`, `h(m) ≤ 256` (`m > 8`). On the **positive side**, every witness `u` of `Triple 4 256 z` (`256 < z`) satisfies `512 ≤ actN (z + 1) u 8` (`triple_seed_act_8_ge_512`) and `65536 ≤ actN (z + 1) u 16` (`triple_seed_act_16_ge_65536`, via transporting `Triple 1 4 16` by `u` and applying `Slide.square` at `256`). On the **negative side**, for `f := LTerm.dot h h` we have `sigN N f = c`, `f(0) = 0`, and `f(b) = h(b)`, so `Slide.square` at `q = 2 ^ n` gives `q * q ≤ h(b) < h(m)` for every `b ≥ q` and `m > b` (`word_0_c_ge_q_act_ge_sq`, `no_descent_word_ge_q`). At `n = 4, c = 4`, raising `h(4)` to any `b ≥ 16` destroys `h(m) ≤ 256` (`no_descent_word_ge_16`). Thus any `Returns`-descent word `h` for the seed is confined to `8 ≤ b ≤ 15`.

## What Is Still Open
- Whether `∃ ys, Least BOGainLimit.gainLimit ys` holds or fails (Row 11 / Row 30, `MIXED-MINIMA`) `[source]`.
- Whether `Returns 65536 4` holds (equivalently, whether `Triple i 256 65536` is realizable for some `4 < i < 256`) `[hand]`.
- Whether any witness `u` of `Triple 4 256 v` satisfies `65536 ≤ actN (v + 1) u b` for some `b ∈ {8, ..., 15}` alongside a word `h` with `h(0) = 4, h(4) = b, h(m) ≤ 256` (`m > b`) `[hand]`.
- All five seed monotonicity conditions in `RoadMixedSeedCriterion.seed_criterion` (places 6–10) and all open critical values `v, w, x, y, z` `[source]`.

## `#print axioms` Output (verbatim)
```text
'LogicUnity.CrossRepo.GeminiMixedDescentThreshold.returns_256_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedDescentThreshold.triple_strict_square_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedDescentThreshold.Returns.square_exact_crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedDescentThreshold.returns_65536_four_requires_triple_at_256' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedDescentThreshold.triple_two_four_ge_256' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedDescentThreshold.returns_16_two_requires_triple_3_4_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedDescentThreshold.triple_witness_act_ge_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedDescentThreshold.triple_seed_act_8_ge_512' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedDescentThreshold.triple_seed_act_16_ge_65536' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedDescentThreshold.word_0_c_ge_q_act_ge_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedDescentThreshold.no_descent_word_ge_q' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedDescentThreshold.no_descent_word_ge_16' depends on axioms: [propext, Classical.choice, Quot.sound]
```
