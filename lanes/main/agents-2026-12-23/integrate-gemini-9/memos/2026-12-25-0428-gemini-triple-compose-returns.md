# Memo: Left-Composition Law for `Triple`/`Returns`, Refutation of `Returns 16 2`, and Seed-Chain Lower Bounds at `256`

**Target:** Row 11 / Row 30 (`MIXED-MINIMA`, `ROW-11-LEAST-COPIES.md`, `BLOCKED-OPUS56.md`)
**Module:** `LogicUnity.CrossRepo.GeminiMixedTripleCompose` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiMixedTripleCompose.lean`)
**Claim:** `2026-12-25-0428-gemini-triple-compose-returns.md` (`DONE`, compiled with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, `EXIT=0`, zero warnings)

## Main Lean Statements (Verbatim, All Hypotheses)

```lean
theorem Triple.compose_left {c i e t : ℕ}
    (hci : c < i) (hie : i < e)
    (h1 : Triple c i e) (h2 : Triple i e t) : Triple c e t

theorem TripleChain.compose_triple {e c x t : ℕ}
    (hch : TripleChain e c x) (hxe : x < e) (htr : Triple x e t) : Triple c e t

theorem Returns.compose_triple {e c t : ℕ}
    (h : Returns e c) (htr : Triple (e - 1) e t) : Triple c e t

theorem triple_three_four_ge_256 {t : ℕ} (h : Triple 3 4 t) : 256 ≤ t
theorem not_returns_16_two : ¬ Returns 16 2
theorem not_returns_16_three : ¬ Returns 16 3

theorem returns_two_lt_65536_iff {y : ℕ} (hy : y < 65536) :
    Returns y 2 ↔ y = 3 ∨ y = 4 ∨ y = 256

def IsSeedChainNode (u : ℕ) : Prop :=
  u = 4 ∨ u = 16 ∨ u = 64 ∨ ∃ k ≤ 7, u = 256 - 2 ^ k

theorem triple_seed_chain_to_four {u t : ℕ} (hu : IsSeedChainNode u)
    (htr : Triple u 256 t) : Triple 4 256 t

theorem triple_seed_chain_ge_tower {u t : ℕ} (hu : IsSeedChainNode u)
    (htr : Triple u 256 t) : 2 ^ (2 ^ 2059) ≤ t

theorem not_triple_seed_chain_65536 {u : ℕ} (hu : IsSeedChainNode u) :
    ¬ Triple u 256 65536

theorem triple_seed_chain_ge_greedy {v w x y z u t : ℕ}
    (g : Greedy v w x y z) (hu : IsSeedChainNode u)
    (htr : Triple u 256 t) : v ≤ t
```

## Verdict

This settles part of the Row 11 / Row 30 programme—specifically, it proves the general unconditional left-composition law for `Triple`/`Returns`, gives a computation-free proof of `¬ Returns 16 2`, `¬ Returns 16 3`, `Triple 3 4 t → 256 ≤ t`, and the exact classification `Returns y 2 ↔ y ∈ {3, 4, 256}` for `y < 65536`, and proves `Triple u 256 t → Triple 4 256 t` (hence `2 ^ (2 ^ 2059) ≤ t`, `v ≤ t`, and `¬ Triple u 256 65536`) for all 11 canonical nodes of `Returns 256 4`—while leaving Row 11's main open problems (`Returns 65536 4`, the exact value of `v`, and existence of a pointwise-least admitted chart) open.

## What Is Still Open

- **Non-chain crossings for `Returns 65536 4`:** By `returns_square_exact_crossing` [Lean] (matching `GeminiMixedDescentThreshold`), `Returns 65536 4` implies `∃ i, 4 ≤ i ∧ i < 256 ∧ Triple i 256 65536`. The 11 canonical `Returns 256 4` nodes (`4, 16, 64, 128, 192, 224, 240, 248, 252, 254, 255`) are ruled out unconditionally [Lean], but all other `i ∈ (4, 256)`—including `32` (not on the canonical `4 → 16 → 64 → 128 → ⋯` chain) and odd/composite indices without a known `TripleChain 256 4 i`—remain open.
- **Least sixth entry `v` and pointwise-least admitted chart:** Finding the least `v` with `Triple 4 256 v`, deciding whether the greedy chart `Greedy v w x y z` (`RoadMixedSeedCriterion`) exists under `I3`/`Leveled`, and settling whether `BOGainLimit.gainLimit` has a pointwise-least admitted chart (Row 11 / Row 30) remain open.
- **`Returns y 2` for `y ≥ 65536`:** Whether `Returns 65536 2` holds is still open (it reduces to `∃ i, 2 ≤ i < 256 ∧ Triple i 256 65536` by `returns_square_exact_crossing` [Lean]).

## `#print axioms` Output (Verbatim)

```text
'LogicUnity.CrossRepo.GeminiMixedTripleCompose.Triple.compose_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleCompose.TripleChain.compose_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleCompose.Returns.compose_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleCompose.tripleChain_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleCompose.triple_three_four_ge_256' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleCompose.not_returns_16_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleCompose.not_returns_16_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleCompose.returns_two_lt_65536_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleCompose.triple_seed_chain_to_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleCompose.triple_seed_chain_ge_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleCompose.not_triple_seed_chain_65536' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedTripleCompose.triple_seed_chain_ge_greedy' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof Summary & Context

1. **General left-composition law (`Triple.compose_left`, `TripleChain.compose_triple`, `Returns.compose_triple`)** [Lean]: At `N = t + 1`, let `w` witness `c ↦ i ↦ e` and `u` witness `i ↦ e ↦ t`. Since `c < i = sigN N u`, `actN N u c = c`, so `.dot u w` has `sigN = c` and maps `c ↦ e ↦ t` via `actN_app`. Inducting along a `TripleChain` yields `TripleChain.compose_triple` and `Returns.compose_triple` unconditionally (no `Leveled`, no `I3`).
2. **Exact `Returns y 2` below `65536`** [Lean]: Sliding `jump_pow 0 : Triple 0 1 2` by `2` gives `Triple 2 3 4` (`triple_two_three_four`). Left-composing with `Triple 3 4 t` yields `Triple 2 4 t`, so `RoadMixedMinima.triple_256` [source] forces `256 ≤ t` (`triple_three_four_ge_256`), replacing the earlier finite-table `t ≥ 17` bound (`GeminiMixedDescentThreshold`, `triples.cpp 17`) [source] with the sharp `256`. Combined with `returns_square_exact_crossing` and `returns_square_barrier` [Lean], this refutes `Returns 16 2` and `Returns 16 3` purely in Lean and proves `Returns y 2 ↔ y ∈ {3, 4, 256}` for all `y < 65536`, identifying `16` as the first missing double-exponential tower value.
3. **Seed-chain lower bounds at `256`** [Lean]: Assembling `Triple 4 16 256` (from `RoadStem256.top_row` [source]), `Triple 16 64 256` (transporting `Four.jump` by `pairWord 1 16`), `Triple 64 128 256` (transporting `gen_triple` by `pairWord 1 4` then `pairWord 1 16`), and `tripleChain_pow 7 k` transported by `jumpWord 128` gives `TripleChain 256 4 u` for all 11 canonical nodes `u ∈ {4, 16, 64, 128, 192, 224, 240, 248, 252, 254, 255}`. Left-composition transfers `Triple u 256 t` to `Triple 4 256 t`, which by `RoadMixedLeastSix.four_far` [source] (formalizing Dougherty II, *Critical Points in an Algebra of Elementary Embeddings, II*, arXiv:math/9503204, Thm 7.2(c) / §8 [source]) forces `2 ^ (2 ^ 2059) ≤ t`, `¬ Triple u 256 65536`, and `v ≤ t` for any `Greedy v w x y z` [Lean].
