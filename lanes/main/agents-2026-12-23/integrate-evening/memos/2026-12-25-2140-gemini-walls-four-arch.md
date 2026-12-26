# Row 37 (`WALLS3`, `n ≥ 4`): An Arch Over the First `s = 2` Crossing

**Module:** `LogicUnity.CrossRepo.GeminiWallsFourArch` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiWallsFourArch.lean`)
**Target:** Row 37 (`WALLS3` for `n ≥ 4`, `BLOCKED-OPUS56.md`, `lanes/main/agents-2026-12-23/walls3-cover-row/NOTE.md`)

## Main Theorem Statement [Lean]

```lean
theorem crossing_row_four_arch {R : Rows} {n : ℕ} {U : Finset O} {f : O → O}
    (h : presents (· ≤ n) false R) (hn : 4 ≤ n) (m : Minimal R n U f)
    {a t : O} (ha : a ∈ U) (ht : t ∈ U) (nt : ¬ R 4 a t) (rt : R 4 (f a) (f t)) :
    ∃ b ∈ U, ∃ y ∈ U, ∃ i ∈ U, ∃ j ∈ U,
      a < b ∧ b ≤ i ∧ i < y ∧ y < j ∧
      R 3 a b ∧ ¬ R 4 a b ∧ R 4 (f a) (f b) ∧
      R 2 b y ∧ ¬ R 3 b y ∧ R 4 a y ∧
      (∀ z ∈ U, b < z → z < y → ¬ (R 2 b z ∧ ¬ R 3 b z ∧ R 4 a z)) ∧
      R 2 b i ∧ R 2 b j ∧
      ((b < i ∧ R 2 i j ∧ ¬ R 2 i y ∧ ¬ R 1 y j) ∨
       (R 3 i j ∧ ¬ R 3 i y ∧ ¬ R 2 y j))
```

General `4 ≤ k ≤ n` version (`crossing_row_ge_three_or_arch`), arch-free exactness (`row_four_exact_of_no_arch`), and the `|U| ≤ 3` corollary (`row_four_exact_of_card_le_three`) are proved in the same file [Lean].

## Verdict

This settles the narrow question of whether an `s = 2` crossing (`b ≤₂ y ∧ ¬ b ≤₃ y ∧ a ≤₄ y`) alone suffices to obstruct row-4 exactness of a minimal covering in pure `Rₙ` (`n ≥ 4`)—it does not, because an arch `b ≤ i < y < j` (`(b < i ∧ i ≤₂ j ∧ ¬ i ≤₂ y ∧ ¬ y ≤₁ j) ∨ (i ≤₃ j ∧ ¬ i ≤₃ y ∧ ¬ y ≤₂ j)`) over the first `s = 2` crossing `y` is forced—and thus settles **part** of Row 37 (all arch-free finite sets `U`, including all `|U| ≤ 3`), while leaving full row-4 exactness (and `HardWallConverseN 4`) open [Lean].

## What Is Still Open

1. Whether the 4-point arch configuration `a < b < y < j` (`a ≤₃ b`, `¬ a ≤₄ b`, `b ≤₂ y`, `¬ b ≤₃ y`, `a ≤₄ y`, `b ≤₃ j`, `¬ y ≤₂ j`, with `i = b`) or the 5-point arch configuration `a < b < i < y < j` (`i ≤₂ j`, `¬ i ≤₂ y`, `¬ y ≤₁ j`, or `i ≤₃ j`, `¬ i ≤₃ y`, `¬ y ≤₂ j`) can actually support a non-exact minimal covering in pure `Rₙ` (`n ≥ 4`), or can be eliminated by moving `y` (or `{y, j}`) down as well [hand].
2. For `k ≥ 5` (`n ≥ 5`), eliminating crossings with `3 ≤ s ≤ k - 2` in `crossing_row_ge_three_or_arch` [hand].
3. Full `HardWallConverseN n` for `n ≥ 4` (`walls3-cover-row/NOTE.md`) [source].

## `#print axioms` Output [Lean]

Checked via `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiWallsFourArch.lean` (exit code 0, zero warnings, no `sorry`, no `native_decide`, no `RoadFiniteProofOrder`):

```text
'LogicUnity.CrossRepo.GeminiWallsFourArch.crossing_row_ge_three_or_arch' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWallsFourArch.crossing_row_four_arch' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWallsFourArch.row_four_exact_of_no_arch' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWallsFourArch.row_four_exact_of_card_le_three' depends on axioms: [propext, choice, Quot.sound]
```

## Proof Mechanism [Lean]

- Starting from `GeminiWallsCrossingGeTwo.crossing_ge_two` (which forces a crossing with `2 ≤ s ≤ k - 2` for `3 ≤ k ≤ n`) [source], assume no crossing has `s ≥ 3` (vacuous at `k = 4`) and let `y` be the least `s = 2` crossing above `b` (`b < y`, `b ≤₂ y`, `¬ b ≤₃ y`, `a ≤₄ y`) [Lean].
- Take `K = [b, y)` (`Init R η b K`). Inside `K`, there are no crossings of row `≥ 2`, so the local filling lemma `fillK_on` (moving only `Bound₁` blocks) applies unchanged, and `GeminiWallsCrossingGeTwo.phiK_up` gives `PhiK` at `f b` using `t = y` (`b ≤₁ y`, `∀ j ∈ K, j < y`) [Lean].
- Upgrade `Psi` to `Psi₂` (`Σ₃` via `sg_psi₂`) by adding `Top R 1 β (w j)` (`Π₁`) on `link₁ := {z ∈ K | z ≤₁ y}` and `Top R 2 β (w j)` (`Π₂`) on `link₂ := {z ∈ K | z ≤₂ y}`. Because `4 ≤ k`, `SenK₂ := ∀ w, PhiK → Psi₂` is `Πₖ` (`pg_senK₂`), transferred from `f a` to `f b` by `f a ≤ₖ f b` [Lean].
- Any `z ∈ link₁` cannot lie in a `Bound₁` block (`x ≤₁ z ≤₁ y` with `b ≤₂ y` would force `b ≤₂ x` by `row_succ_respects`), so `fillK_on` leaves every `link₁` and `link₂` point fixed at `f z`. At `E = f y`, `a ≤₄ y` gives both `f a ≤₃ E` (transferring `Psi₂` down to `f a`) and `Cof R j E` for `j < 2` (`top_ends` + `top_iff`), turning `f z ≤₁ E` and `f z ≤₂ E` into `Top R 1` and `Top R 2` [Lean].
- Moving `K` below `f b` (`move_downK₂`) preserves all internal relations and all outgoing `l = 1` edges (`i ≤₁ j` with `j ≥ y` implies `i ≤₁ y`, hence `link₁ i`), all outgoing `l = 2` edges with `i ≤₂ y` (`link₂ i`, and `b ≤₂ i ≤₂ j`), and cannot meet `i ≤₃ y` (which would force `i ∈ Bound₂` with `i < y`, contradicting minimality of `y`). Hence minimality of `f` forces an arch `b ≤ i < y < j` with `(b < i ∧ i ≤₂ j ∧ ¬ i ≤₂ y ∧ ¬ y ≤₁ j) ∨ (i ≤₃ j ∧ ¬ i ≤₃ y ∧ ¬ y ≤₂ j)` [Lean].
- Since `a < b ≤ i < y < j` gives four distinct points `a < b < y < j` in `U`, any `U` with `U.card ≤ 3` is automatically exact through row 4 (`row_four_exact_of_card_le_three`) [Lean].
