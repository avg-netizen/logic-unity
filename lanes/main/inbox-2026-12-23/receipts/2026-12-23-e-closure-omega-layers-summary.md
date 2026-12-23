# E-CLOSURE Progress Receipt: Climbing ω Layer Ends Beyond `gap_beyond_first_layer`

- **Date**: 2026-12-23
- **Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-1417-gemini-e-closure.md`
- **Deliverable (Lean 4)**: `/srv/vault/_Inbox/gemini/logic-unity/2026-12-23-JointPinsClosureHorizonOmega.lean`
- **Base Checkpoint**: `LogicUnity.CrossRepo.JointPinsClosure.gap_beyond_first_layer` (`JointPinsClosureHorizonLayer.lean`)

## Status

**CLOSURE on E (`(iterCore hreg 1).1 = coreLimit hreg`) remains open**, and this deliverable pushes the verified obstruction strictly past the first layer end `j` in `gap_beyond_first_layer` through an entire ω-sequence of layer ends `jseq 0 < jseq 1 < ...` to their supremum `u < l` below the horizon `l`.

## What Was Proved (Kernel-Checked)

All theorems are in namespace `LogicUnity.CrossRepo.JointPinsClosure` in `2026-12-23-JointPinsClosureHorizonOmega.lean`:

1. **`MarkFromRoot d r u`** (finite witness forcing `u ≤ f u` on any `PosCopy` fixing `d` and not lowering `r`, with witness set `< m` for any `u < y < m`):
   - `MarkFromRoot.of_blockThrough`: lifts `InteriorRoof.relative_roof : BlockThrough d r c c` to `MarkFromRoot d r c`.
   - `MarkFromRoot.succ`, `MarkFromRoot.finiteLayer`: propagates through successors and finite layers.
   - `MarkFromRoot.layerEnd`: crosses a `LayerEnd u v` using `Reach v v'` (`v ⋖ v'`), since any `f v < v` strictly above `u` would lie in `FiniteLayer u (f v)` (a successor), contradicting `Reach (f v) (f v')`.
2. **`not_finiteLayer_to_horizon`**: No stage `u ≥ j` carrying `FixedBelow d u δ`, `MarkFromRoot d r u`, and no cofinal points in `[j, u]` can satisfy `FiniteLayer u l`; otherwise `FixedBelow d l' δ`, `CofinalCover (o) d l'`, and `ProtectedThroughAct (o) d l t δ` hold, contradicting `MaxCofinalCover.bounds` at `l'` (`l ⋖ l'`).
3. **`LayerStage.step`**: Advances any stage `v` to the next `LayerEnd v v'` strictly below `l`, propagating `FixedBelow`, `MarkFromRoot`, `RowGuard` (via `reach_parent_of_gap` + `FixedBelow.row`), `¬ReachCofinal`, and `¬FiniteLayer v' l`.
4. **`gap_beyond_omega_layers`**: From `(iterCore hreg 1).1 < coreLimit hreg`, constructs an infinite strictly increasing sequence `jseq : ℕ → Ω` with `jseq 0 = j` and `LayerEnd (jseq n) (jseq (n + 1))` and its supremum `u` satisfying:
   - `j < u < l` (strictly below `l` via `FixedBelow.further` and `B.top.top.2`),
   - `∀ n, FixedBelow d (jseq n) δ ∧ RowGuard d (jseq n) t δ`,
   - `∀ v, j ≤ v → v < u → ¬ReachCofinal v v`,
   - `FixedBelow d u δ`, `FlatRoof d u`, `CofinalCover (o) d u`, `SpineStop d u`, and `¬IncomingPin d u`,
   - **Dichotomy at `u`**:
     - either `ReachCofinal u u ∧ GuardTail d u t δ ∧ (AnyMotion (o) d u → SourceRow (o) d u t δ)`,
     - or `¬ReachCofinal u u ∧ RowGuard d u t δ`.
5. **`mark_of_directPin_above`**: At `u > j` with `∀ z, j ≤ z → z < u → ¬ReachCofinal z z` and `MarkFromRoot d r j`, any outgoing `DirectPin u w k` forces `u ≤ f u` on any `PosCopy` fixing `d` and not lowering `r` (with witness set `< m` for any `m > k`), since `f u` inherits `ReachCofinal (f u) (f u)` and cannot fall into `[j, u)`.

## Exact Frontier / Remaining Blocker at `u = sup_n (jseq n)`

At `u = j_ω < l`, `MarkFromRoot d r u` does not follow automatically from `∀ n, MarkFromRoot d r (jseq n)` because a finite `PosCopy` domain `F` only constrains finitely many `jseq n`, leaving `f u` free to land on a higher limit `jseq k < u` when `x i = u < y i ≤ l` and `y i` lies above the greatest reach `l_u` of `u` (so `RowGuard d u t δ` does not fire). Closing `FixedBelow` past `u = j_ω` requires either:
- producing an outgoing `DirectPin u w k` (which immediately unlocks `mark_of_directPin_above`), or
- ruling out a jump `x i = u < y i ≤ l` with `l_u < y i` directly from `FlatRoof d u` / `GuardTail d u t δ` / `RowGuard d u t δ`.

## Verification Receipt

Command run on the exact inbox deliverable:
```sh
LEAN_PATH="/srv/vault/projects/logic-unity/lean/.lake/build/lib/lean" \
  /srv/vault/projects/gemini-mcp/bin/lean \
  /srv/vault/_Inbox/gemini/logic-unity/2026-12-23-JointPinsClosureHorizonOmega.lean
```
- Exit status: `0` (zero errors, zero warnings)
- `grep -n "sorry\|native_decide\|axiom "`: no matches
- `#print axioms` output:
  - `LogicUnity.CrossRepo.JointPinsClosure.mark_of_directPin_above`: `[propext, Classical.choice, Quot.sound]`
  - `LogicUnity.CrossRepo.JointPinsClosure.not_finiteLayer_to_horizon`: `[propext, Classical.choice, Quot.sound]`
  - `LogicUnity.CrossRepo.JointPinsClosure.LayerStage.step`: `[propext, Classical.choice, Quot.sound]`
  - `LogicUnity.CrossRepo.JointPinsClosure.gap_beyond_omega_layers`: `[propext, Classical.choice, Quot.sound]`
