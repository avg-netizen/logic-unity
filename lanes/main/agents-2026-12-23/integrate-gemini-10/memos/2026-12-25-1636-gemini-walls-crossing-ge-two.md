# Eliminating the `s = 1` Crossing for Minimal Coverings in Every Pure `Rₙ` (`3 ≤ k ≤ n`)

**Module**: `LogicUnity.CrossRepo.GeminiWallsCrossingGeTwo` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiWallsCrossingGeTwo.lean`)
**Target**: Row 37 (`WALLS3` for `n ≥ 4`, `lanes/main/agents-2026-12-23/walls3-cover-row/NOTE.md`)
**Status**: DONE (compiles cleanly with zero errors, zero warnings, no `sorry`, no `native_decide`, no `RoadFiniteProofOrder`)

## 1. Exact Lean Statements of Main Theorems [Lean]

```lean
theorem crossing_row_ge_two {R : Rows} {n : ℕ} {U : Finset O} {f : O → O}
    (h : presents (· ≤ n) false R) {k : ℕ} (k3 : 3 ≤ k) (kn : k ≤ n) (m : Minimal R n U f)
    (low : ∀ x ∈ U, ∀ y ∈ U, ∀ l, 1 ≤ l → l < k → R l (f x) (f y) → R l x y) {a t : O} (ha : a ∈ U) (ht : t ∈ U)
    (nt : ¬ R k a t) (rt : R k (f a) (f t)) :
    ∃ b ∈ U, ∃ y ∈ U, a < b ∧ b < y ∧ R (k - 1) a b ∧ ¬ R k a b ∧ R k (f a) (f b) ∧
      ∃ s, 2 ≤ s ∧ s + 2 ≤ k ∧ R s b y ∧ ¬ R (s + 1) b y ∧ R (s + 2) a y

theorem row_three_exact_of_crossing {R : Rows} {n : ℕ} {U : Finset O} {f : O → O}
    (h : presents (· ≤ n) false R) (hn : 3 ≤ n) (m : Minimal R n U f)
    {a t : O} (ha : a ∈ U) (ht : t ∈ U) (rt : R 3 (f a) (f t)) : R 3 a t

theorem crossing_row_four {R : Rows} {n : ℕ} {U : Finset O} {f : O → O}
    (h : presents (· ≤ n) false R) (hn : 4 ≤ n) (m : Minimal R n U f)
    {a t : O} (ha : a ∈ U) (ht : t ∈ U) (nt : ¬ R 4 a t) (rt : R 4 (f a) (f t)) :
    ∃ b ∈ U, ∃ y ∈ U, a < b ∧ b < y ∧ R 3 a b ∧ ¬ R 4 a b ∧ R 4 (f a) (f b) ∧
      R 2 b y ∧ ¬ R 3 b y ∧ R 4 a y
```

## 2. Scope Verdict [Lean]

This settles the narrow question (whether the `s = 1` crossing `b ≤₁ y ∧ ¬ b ≤₂ y ∧ a ≤₃ y` from `RoadRowCrossing.crossing_row` can be the sole crossing for a first new row-`k` relation in pure `Rₙ`, `3 ≤ k ≤ n`: **no**, a crossing with `2 ≤ s ≤ k - 2` must exist), advancing part of Row 37 (`WALLS3` for `n ≥ 4`) by eliminating `s = 1` for all `k ≥ 3` and isolating `s = 2` as the unique remaining crossing at `k = 4`, without yet settling `HardWallConverseN 4`.

## 3. What Is Still Open & `#print axioms` Output

- **Still open [hand]**: Eliminating the `s = 2` crossing (`b ≤₂ y ∧ ¬ b ≤₃ y ∧ a ≤₄ y`) for `k = 4` (which would yield `minimal_exact` in pure `R₄` and `HardWallConverseN 4` via `Walls3CoverRepair.compressed_witness`), and more generally eliminating crossings `2 ≤ s ≤ k - 2` for `k ≥ 4` (or constructing a minimal covering in pure `R₄` that adds a row-4 edge via an `s = 2` crossing).
- **Exact `#print axioms` output** (from `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiWallsCrossingGeTwo.lean`) [Lean]:
```text
'LogicUnity.CrossRepo.GeminiWallsCrossingGeTwo.crossing_row_ge_two' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWallsCrossingGeTwo.row_three_exact_of_crossing' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWallsCrossingGeTwo.crossing_row_four' depends on axioms: [propext, choice, Quot.sound]
```

## 4. Proof Method & Structural Bottleneck for `s = 2`

- **How `s = 1` is eliminated for all `3 ≤ k ≤ n` [Lean]**: Combine `RoadRowCrossing.New.Pl` (`Π_{k-1}`, carrying `Top R m` for all `1 ≤ m < k`) with the `RoadWalls3CoverExact` block-moving clause for `Bound₁ y := K y ∧ ¬ R 2 (η b) (η y) ∧ R 3 (η a) (η y)` (`Π₂ ≤ Π_{k-1}`). Assuming no crossing with `t ≥ 2`:
  1. In `fillK`, every unmoved `j ∈ K` has `∀ t, ¬ Cross R η k a b j t` (`t = 0` blocked by `K j → b ≤₁ j`; `t = 1` blocked by `¬ mv j`; `t ≥ 2` blocked by `no2`), so `RoadRowCrossing.New.edge` uniformly supplies `m < k`, `i ≤ₘ b`, and `a ≤ₘ j`, and `Top R m (f a) (p i)` closes the edge for every `m < k`.
  2. For `i < r j ≤ j` in `K` with `¬ mv i` and `i ≤ₘ j`, `m ≥ 2` gives `i ≤₂ r j`, hence `a ≤₃ i` (from `a ≤₃ r j`) and `¬ b ≤₂ i` (since `b ≤₂ i ≤₂ r j` would contradict `¬ b ≤₂ r j`), forcing `Bound₁ i`, contradiction. Thus `m = 1`, closed by `rowOne_between`.
  3. `SenK` has complexity `Πₖ` (since `PhiK` is `Π_{k-1}` and `Psi` is `Σ₂` with `2 ≤ k - 1`), so `f a ≤ₖ f b` transfers `SenK` up to `f b` in `move_downK` and `∃ p, PhiK` down to `f a` in the fallback branch.
- **Why `s = 2` does not immediately follow by the same template [hand]**: For `y` with `b ≤₂ y ∧ ¬ b ≤₃ y ∧ a ≤₄ y`, moving `Blk₁ y = {j : y ≤₁ j}` below `f y` breaks on incoming `m = 2` edges `i ≤₂ j` from `i < y` with `b ≤₂ i` (which no longer forces `¬ b ≤₂ i`), while moving only `Blk₂ y = {j : y ≤₂ j}` requires `w j ≤₁ f y` for incoming `m = 2` and outgoing `m = 1` edges, which in `phi_up` at `f b` cannot be witnessed directly by `f j` at `f t` when `¬ j ≤₁ t`.
