# Row 11 (`MIXED-MINIMA`): Shifted Square-Crossing Barrier, Exact `Returns 16 r` Classification, and Unconditional `Returns y r` Classification for `5 ≤ r < 16` Below `2^(2^2059)` (Modulo `y = 256`)

**Module:** `LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen`
**File:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiMixedReturnsFiveToFifteen.lean`
**Status:** `DONE` (checked with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, `EXIT=0`, zero warnings, no `sorry`, no `native_decide`, no `RoadFiniteProofOrder`; imports only repository modules `RoadStem256` and `RoadMixedMinimaResidualColumns`). `[Lean]`

## Exact Lean Statements (with all hypotheses)

```lean
theorem triple_shifted_square_barrier {b n c x y : ℕ}
    (hdvd : 2 ^ n ∣ b) (d : Returns (2 ^ n) 1)
    (hb : b < c) (hl : c < b + 2 ^ n) (hx : b + 2 ^ n ≤ x)
    (htr : Triple c x y) : b + 2 ^ n * 2 ^ n ≤ y

theorem triple_shifted_strict_square_barrier {b n c x y : ℕ}
    (hdvd : 2 ^ n ∣ b) (d : Returns (2 ^ n) 1)
    (hb : b < c) (hl : c < b + 2 ^ n) (hx : b + 2 ^ n < x)
    (htr : Triple c x y) : b + 2 ^ n * 2 ^ n < y

theorem no_shifted_square_cross {b n c y : ℕ}
    (hdvd : 2 ^ n ∣ b) (d : Returns (2 ^ n) 1)
    (hb : b < c) (hl : c < b + 2 ^ n) (hu : b + 2 ^ n < y)
    (h : Returns y c) : b + 2 ^ n * 2 ^ n ≤ y

theorem returns_block4_zero_iff {b y : ℕ} (h4 : 4 ∣ b) (hy : y ≤ b + 4) :
    Returns y b ↔ y = b + 1 ∨ y = b + 2 ∨ y = b + 4

theorem returns_block4_one_iff {b y : ℕ} (h4 : 4 ∣ b) (hy : y ≤ b + 4) :
    Returns y (b + 1) ↔ y = b + 2 ∨ y = b + 4

theorem returns_block4_two_iff {b y : ℕ} (h4 : 4 ∣ b) (hy : y ≤ b + 4) :
    Returns y (b + 2) ↔ y = b + 3 ∨ y = b + 4

theorem returns_block4_three_iff {b y : ℕ} (hy : y ≤ b + 4) :
    Returns y (b + 3) ↔ y = b + 4

theorem returns_sixteen_iff {r : ℕ} (hr1 : 1 ≤ r) (hr16 : r < 16) :
    Returns 16 r ↔ r = 1 ∨ r = 4 ∨ r = 8 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15

theorem returns_five_iff_lt_256 {y : ℕ} (hy : y < 256) : Returns y 5 ↔ y = 6 ∨ y = 8
theorem returns_six_iff_lt_256 {y : ℕ} (hy : y < 256) : Returns y 6 ↔ y = 7 ∨ y = 8
theorem returns_seven_iff_lt_256 {y : ℕ} (hy : y < 256) : Returns y 7 ↔ y = 8
theorem returns_eight_iff_lt_256 {y : ℕ} (hy : y < 256) :
    Returns y 8 ↔ y = 9 ∨ y = 10 ∨ y = 12 ∨ y = 16
theorem returns_nine_iff_lt_256 {y : ℕ} (hy : y < 256) : Returns y 9 ↔ y = 10 ∨ y = 12
theorem returns_ten_iff_lt_256 {y : ℕ} (hy : y < 256) : Returns y 10 ↔ y = 11 ∨ y = 12
theorem returns_eleven_iff_lt_256 {y : ℕ} (hy : y < 256) : Returns y 11 ↔ y = 12
theorem returns_twelve_iff_lt_256 {y : ℕ} (hy : y < 256) :
    Returns y 12 ↔ y = 13 ∨ y = 14 ∨ y = 16
theorem returns_thirteen_iff_lt_256 {y : ℕ} (hy : y < 256) : Returns y 13 ↔ y = 14 ∨ y = 16
theorem returns_fourteen_iff_lt_256 {y : ℕ} (hy : y < 256) : Returns y 14 ↔ y = 15 ∨ y = 16
theorem returns_fifteen_iff_lt_256 {y : ℕ} (hy : y < 256) : Returns y 15 ↔ y = 16

theorem triple_four_to_256_far {i j y : ℕ}
    (h4i : 4 ≤ i) (hi256 : i < 256) (h256j : 256 ≤ j) (htr : Triple i j y) :
    2 ^ (2 ^ 2059) ≤ y

theorem returns_ge_four_gt_256_far {r y : ℕ}
    (h4r : 4 ≤ r) (hr256 : r < 256) (hy : 256 < y) (hret : Returns y r) :
    2 ^ (2 ^ 2059) ≤ y

theorem not_returns_five_to_fifteen_gt_256_lt_tower {r y : ℕ}
    (hr5 : 5 ≤ r) (hr16 : r < 16) (h256 : 256 < y) (hy : y < 2 ^ (2 ^ 2059)) :
    ¬ Returns y r
```

## Scope Verdict

This settles the claimed narrow question completely — proving the general shifted square-crossing law unconditionally, classifying `Returns 16 r` for all `1 ≤ r < 16`, classifying `Returns y r` for every `5 ≤ r < 16` and all `y < 256`, and excluding all `256 < y < 2^(2^2059)` — while settling only a bounded-height (`r < 16`, `y < 2^(2^2059)`) slice of Row 11 (`MIXED-MINIMA`) overall. `[Lean]`

## What Is Still Open

- Which `r ∈ {5, ..., 15}` (and more generally `5 ≤ r < 256`) satisfy `Returns 256 r` (the sole remaining undecided point below `2^(2^2059)` for every `5 ≤ r < 16`). `[hand]`
- Whether any `y ≥ 2^(2^2059)` satisfies `Returns y r` for `2 ≤ r < 256`. `[conj]`
- Row 11 (`MIXED-MINIMA`) itself (`∃ ys, Least BOGainLimit.gainLimit ys` and the threshold for least copies in `RoadMixedLeastSix`). `[source]`

## Proof Mechanism

- **Shifted square-crossing (`no_shifted_square_cross`, `triple_shifted_square_barrier`):** Applies `Slide.divides` and `Slide.square` (Dougherty 1995, *Critical points in an algebra of elementary embeddings, II*, Theorem 7.2) to the first step of `Returns y c` crossing `b + 2^n`, forcing `b + 2^n * 2^n ≤ y`. `[Lean][source]`
- **Block-of-4 & `Returns 16 r` (`returns_block4_*`, `returns_sixteen_iff`, `returns_five_iff_lt_256`..`returns_fifteen_iff_lt_256`):** Combines `Slide.returns` at `4 ∣ b` with `no_shifted_square_cross` at `(b, 2^1)` and `(b, 2^2)` (ruling out `r ∈ {5, 6, 7}` on `(8, 256)` and `r ∈ {9, 10, 11}` on `(12, 256)`), `RealizeTapeGaps.triple` (ruling out `r = 8` on `(12, 16)`), `Returns.no_square_cross` at `2^4 = 16` (ruling out `(16, 256)`), and `RoadMixedMinima.triple_256` (ruling out `Returns 16 2` and `Returns 16 3`). `[Lean]`
- **Tower barrier above `256` (`triple_four_to_256_far`, `returns_ge_four_gt_256_far`):** Pulls any `256`-crossing triple `Triple i j y` (`4 ≤ i < 256 ≤ j`) down `Returns 256 4` (from `RoadStem256.top_row` and `Width.pair_square`), pushes `RoadStem256.triple_two_four` to build `Chain 2 4 2 t` (`t ≤ y`), and invokes `RoadMixedMinima.Chain.column_count` (Dougherty 1993, Ann. Pure Appl. Logic 65, §2, Lemmas 2–5). `[Lean][source]`

## `#print axioms` Output (verbatim)

```text
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.triple_shifted_square_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.triple_shifted_strict_square_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.no_shifted_square_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_block4_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_block4_one_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_block4_two_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_block4_three_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_sixteen_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_five_iff_lt_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_six_iff_lt_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_seven_iff_lt_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_eight_iff_lt_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_nine_iff_lt_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_ten_iff_lt_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_eleven_iff_lt_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_twelve_iff_lt_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_thirteen_iff_lt_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_fourteen_iff_lt_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_fifteen_iff_lt_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.triple_four_to_256_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_ge_four_gt_256_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.not_returns_five_to_fifteen_gt_256_lt_tower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
