# Memo: Unconditional Classification of `Returns y 4` Below `2^(2^2059)`

- **Module**: `LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiMixedReturnsFourLtTower.lean`)
- **Claim**: `2026-12-25-1159-gemini-returns-four-lt-tower.md` (`DONE`, compiled cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, zero errors, zero warnings)
- **Target**: Row 11 (`MIXED-MINIMA`), `lanes/main/agents-2026-12-23/handover-11-12/ROW-11-LEAST-COPIES.md`

## Main Theorem Statements (Exact Lean, All Hypotheses)

```lean
theorem returns_four_iff_lt_tower {y : ℕ} (hy : y < 2 ^ (2 ^ 2059)) :
    Returns y 4 ↔ y = 5 ∨ y = 6 ∨ y = 8 ∨ y = 16 ∨ y = 256

theorem triple_pow_two_ge {k x y : ℕ} (hx : 2 ^ (k + 1) ≤ x) (h : Triple (2 ^ k) x y) :
    2 * x ≤ y

theorem triple_four_eight_ge {y : ℕ} (h : Triple 4 8 y) : 16 ≤ y

theorem returns_slide_square_barrier {p n x y : ℕ} (s : Slide p (2 ^ n))
    (r : Returns (2 ^ n) 1) (hpx : p < x) (hxb : x < p + 2 ^ n)
    (hby : p + 2 ^ n < y) (h : Returns y x) : p + 2 ^ n * 2 ^ n ≤ y

theorem actN_pow_of_triple_one_pow_sq {N n : ℕ} {f : LTerm} (hn : 1 ≤ n)
    (hN : 2 ^ (2 * n) < N) (hsig : sigN N f = 1) (h1 : actN N f 1 = 2 ^ n)
    (h2n : actN N f (2 ^ n) = 2 ^ (2 * n)) :
    ∀ k ≤ n, actN N f (2 ^ k) = 2 ^ (n + k)

theorem returns_ge_four_below_256_far {r y : ℕ} (h4 : 4 ≤ r) (hr : r < 256)
    (hy : 256 < y) (h : Returns y r) : 2 ^ (2 ^ 2059) ≤ y
```

## Scope Verdict

This settles the narrow question of the exact unconditional `Returns y 4` spectrum below `2^(2^2059)` (including `Triple 4 8 y → 16 ≤ y` and `¬ Returns 12 4`), and settles one concrete structural piece of the Row 11 (`MIXED-MINIMA`) `Returns`/`Triple` landscape without settling whether `BOGainLimit.gainLimit` admits a pointwise-least chart.

## What Is Still Open

- Whether `BOGainLimit.gainLimit` has a pointwise-least admitted chart (`Least BOGainLimit.gainLimit ys`), or whether some `e > 256` yields `Triple 4 e t` with `t < v` (where `v` is the least `t` with `Triple 4 256 t` under `Leveled`) [source: `ROW-11-LEAST-COPIES.md`, `RoadMixedLeastSix.lean`, `GeminiSeedTransport.lean`].
- The `Returns y 4` spectrum at and above `2^(2^2059)` (in particular whether `Returns v 4` holds for the minimal `Triple 4 256 v`, and whether `Returns y 1` holds at `y = 65536`) [conj].
- Classification of `Returns y r` below `2^(2^2059)` for general `r ≥ 5` (e.g., `r = 5, 6, 7, 8`) [conj].

## Proof Summary & General Laws

1. **Dyadic doubling barrier (`triple_pow_two_ge`, `triple_pow_two_gt`, `triple_four_eight_ge`)** [Lean]: Transporting `jump_pow k : Triple 0 (2^k) (2^(k+1))` by any witness `f` of `Triple (2^k) x y` with `2^(k+1) ≤ x` gives `Triple 0 x (actN N f (2^(k+1)))`, whence `2 * x ≤ actN N f (2^(k+1)) ≤ y` by `RealizeTapeGaps.triple` (strict if `2^(k+1) < x`). For `k = 2, x = 8`, this gives `16 ≤ y` and refutes `Triple 4 8 12` (matching our earlier `A_13` table check where all 16 numerals with `v_2(a) = 4` and `4 ↦ 8` sent `8 ↦ ≥ 13`) [Lean, computation].
2. **Translated square barrier (`returns_slide_square_barrier`)** [Lean]: Induction on `Returns y x` combined with `Slide.square` (following Dougherty II, arXiv:math/9503204, Theorem 3.1 [source]) forces `p + 2^n * 2^n ≤ y` whenever `Returns y x` crosses `p + 2^n` from `(p, p + 2^n)`. Applied to `(p, n) = (4, 1), (4, 2), (0, 4)`, this eliminates `y = 7` (via `x = 5`), `8 < y < 16` (via `4 < x < 8`), and `16 < y < 256` unconditionally [Lean].
3. **Power-of-two rigidity (`actN_pow_of_triple_one_pow_sq`) and `Returns 256 4`** [Lean]: `Slide.stretch` below and backward `jump_pow` transport above force any witness of `Triple 1 (2^n) (2^(2*n))` to map `2^k ↦ 2^(n+k)` for all `k ≤ n`. Combining `RoadStem256.orbit14` (Dougherty II §8 [source]) with `Four.jump` via `triple_comp` gives `Triple 1 16 256`, hence `Triple 16 64 256`, `Triple 64 128 256`, `Returns 256 16`, `Returns 256 4`, and `Returns 256 1` [Lean].
4. **Far barrier (`returns_ge_four_below_256_far`)** [Lean]: Any `Returns y r` with `4 ≤ r < 256 < y` crosses `256` at some `Triple c x y` (`4 ≤ c < 256 ≤ x`); if `c = 4`, `GeminiSeedTransport.four_far_ge` applies directly, and if `4 < c`, `returns_256_4.reduce` produces `Triple 4 z t` with `256 ≤ z` and `t ≤ y`, again giving `2^(2^2059) ≤ y` [Lean].

## Verbatim `#print axioms` Output

```
'LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.triple_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.triple_pow_two_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.triple_pow_two_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.triple_four_eight_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.returns_slide_square_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.actN_pow_of_triple_one_pow_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.returns_256_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.returns_ge_four_below_256_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.returns_four_iff_lt_tower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.returns_four_iff_le_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.not_returns_twelve_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
