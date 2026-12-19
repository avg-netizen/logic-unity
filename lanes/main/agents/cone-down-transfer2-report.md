# CONE Down, level 2: report of the Claude lane (Transfer2), 2026-12-18

Claim: `_Inbox/gemini/logic-unity/claims/2026-12-18-2204-claude-lane-cone-down-transfer2.md`.

**Outcome: (a) not reached, (b) not reached, (c) reached in one direction only.** Level 2 of Down is
reduced, in Lean, to one statement about the empty level-two tree, `SStart`. The shape of
`pendingK 2 0 .z` (both kinds of `.ask`) is no longer part of the gap. `SStart` is **not proved**.
I did not show the converse (that level 2 implies `SStart`), so this is not an equivalence.

## Files

- `lean/LogicUnity/CrossRepo/ConeDownLaneSTower.lean` (new, 438 lines). It imports
  `ConeDownStrMTest` and `ConeDownUnrestrictedPsi2` and uses no inbox module.
  `lanes/main/lb.sh ConeDownLaneSTower` reports 0 errors and 0 warnings. There is no `sorry`, no
  `native_decide` and no `axiom`.
- This report.
- I made no inbox copies, edited no existing file, and committed nothing.

## The idea

Down's level-one engine proves `MultiStrongK 2 1 (capN 2) (pendingK 2 0 .z)` with `evalM 1` as
its measure. It does this in three steps:
- `startK`: `.z` has strength `Ω₂`.
- `boostK` and `towerK`: these take the strength to `ε_{Ω₂+1} = capN 2`.
- A `stageRel` comparison puts `pendingK 2 0 .z` above `nodeF (seedK 2) .z .z`.

This module reruns the same three steps with the measure replaced by level-zero strength
`sVal = strM 2 0`, on the `STest` architecture of `ConeDownStrMTest`. Everything goes through
except `startK`.

## Theorems proved [Lean]

All are in namespace `LogicUnity.CrossRepo.ConeDownLaneSTower`.

**Definitions**

| Name | Meaning |
|---|---|
| `gBodies` | An `STest` on `C (sig 1)`. Its lift is tested only on operator families that are globally strict (`IncStage 0`). This is a weaker test than `sExtBodies`, but it still feeds `sOrbit_reflect`. |
| `stageS m` / `stT m` | The multi-stage tower on `Tree (sig 2)`. Stage 0 lifts `gBodies` along `readScoped (zeroK 1)` over globally extensive bodies (`ExtStage0`). Stage `m+1` promotes stage `m` along `(algsK 2).i`. The relation `sStageRel` is the two-level analogue of `stageRel 1`: every `(algsK 2).i` stack, then `readScoped (zeroK 1) c · g x`, compared under `stageRel 0` at every level-zero input. |
| `SMulti α T` | `∀ m, (stT m).R 0 α (one T)`: multi-stage level-one strength measured by level-zero strength. |
| `SStart` | `SMulti (ΩN 2) .z` |
| `aboveS i` | `{y : Tree (sig 1) \| i ≤ sVal y}` |
| `SNodesB i` | Body iteration law: if `K` is globally extensive and `gBodies.R p t K`, then `gBodies.R p (t + ω^i) (pair (algsK 1).b K (aboveS i))`. This is `nodesK_extBodies` at level one with `evalM 1` replaced by `sVal`. |
| `SNodesT m i` | The same iteration law at stage `m`, for `fun a y => (innerAlgK 1).i a (weaken y)`. This is `nodesK_stageT` with `sVal`. |

**Theorems**

| Name | Statement |
|---|---|
| `gBodies_muK_one` | `gBodies.R 0 0 (one (muK 1))` |
| `sMulti_boost` | `SMulti t u → SMulti (bill t t) (seedK 2 u)` |
| `sMulti_tower` | `SMulti t u → SMulti (nfp (ω^·) (t+1)) (nodeF (seedK 2) .z u)` |
| `capN_two_eq_nfp` | `capN 2 = nfp (ω^·) (ΩN 2 + 1)` |
| `gBodiesRel_nodeF_seedK_le_pendingK` | For every globally extensive `c`, `readScoped (zeroK 1) c (pendingK 2 0 .z)` dominates `readScoped (zeroK 1) c (nodeF (seedK 2) .z .z)` at every `x` and on every globally strict operator. This is the stage-0 comparison; it uses `ConeDownUnrestrictedPsi2.evalM_evalStage_readScoped_dy_seedK_le_pendingK_two`. |
| `sLiftG_pendingK_of_nodeF` | Stage-0 strength passes from `nodeF (seedK 2) .z .z` to `pendingK 2 0 .z`. |
| `topBridge_two_two_of_sLiftG` | `SLiftG 0 (capN 2) (one (pendingK 2 0 .z)) → TopBridge 2 2 ∧ L 2 < H 5` |
| **`level_two_of_sStart`** | **`SStart → TopBridge 2 2 ∧ L 2 < H 5`** |
| `sMulti_capN_of_sStart` | `SStart → SMulti (capN 2) (nodeF (seedK 2) .z .z)` |
| `sGround_R_large`, `gBodies_R_large`, `stT_R_large` | At floors `≥ Ω₂` the tests hold for globally strict or extensive families. |
| `sLiftG_zero_of_nodes` | `(∀ i < Ω₂, SNodesB i) → (stT 0).R 0 Ω₂ (one .z)`. This is the `strongExtK_zero` diagonal. |
| `stT_succ_zero_of_nodes` | `(∀ i < Ω₂, SNodesT m i) → (stT (m+1)).R 0 Ω₂ (one .z)`. This is the `startK` diagonal, through `evalStage_algsK_i_zero`. |
| `sStart_of_nodes` | `(∀ i < Ω₂, SNodesB i) → (∀ m, ∀ i < Ω₂, SNodesT m i) → SStart` |
| **`level_two_of_nodes`** | **The same hypotheses → `TopBridge 2 2 ∧ L 2 < H 5`** |

`TopBridge 2 2` (that is, `L 2 < H 5`) closes level 2 just as `Transfer2` (`L 2 < H 4`) would.
The route goes through `SLiftG`, not `Transfer2`, so `Transfer2` itself is still not proved.

## Axioms (from `#print axioms` in the module)

`gBodies`, `stageS`, `sMulti_boost`, `sMulti_tower`, `gBodiesRel_nodeF_seedK_le_pendingK`,
`sLiftG_pendingK_of_nodeF`, `topBridge_two_two_of_sLiftG`, `level_two_of_sStart`,
`sLiftG_zero_of_nodes`, `stT_succ_zero_of_nodes`, `level_two_of_nodes`: each prints
`[propext, Classical.choice, Quot.sound]`.

## What remains (the single open statement)

**`SStart`**: the empty level-two tree has level-one strength `Ω₂` at every stage, when outputs
are measured by level-zero strength. Unfolded, this is the `zeroK 1` diagonal (at stage 0) and the
`(algsK 2).i · .z` diagonal (at stage `m+1`) over level-one inputs `x`, with the floor read off as
`sVal x`.

`SStart` follows from the measured iteration laws `SNodesB i` and `SNodesT m i` for all `i < Ω₂`
[Lean, `sStart_of_nodes`]. Those laws are the actual hard core. They say that iterating a body along
a level-one tree `y` adds `ω^i` once `sVal y ≥ i`. For `i ≤ Ω₁` the family `aboveS i` is every
tree, because `sVal ≥ Ω₁`, so the content is the range `Ω₁ < i < Ω₂`. I have not proved either law
for any `i`.

## Why the iteration law does not come from the existing engine [paper]

1. In `nodesK_extBodies` the successor and `.ask` steps pick a structural predecessor of `y`.
   - For `.ask` it is the branch attaining an infimum. That works because `evalM 1` takes the
     infimum over branches.
   - Under `sVal`, a root `.ask 0 h` is resolved by the level-zero input `w₀`. So the predecessor
     would be `h w₀`, while the test relation `sGroundRel x` needs one predecessor for all `w₀`.
     This is the known pointwise obstruction (`not_baseK_pointwise_diagonal`,
     `tailStrM_diag_collapse`) in the place where it actually bites.
2. Even at `.s` the step needs an upper bound: from `sVal (.s y') ≥ i+1` we would need
   `sVal y' ≥ i`. `strM` is a supremum of lower tests, so nothing in the repo gives such upper bounds.
3. So a proof of the iteration law must use the *evidence* for `sVal y ≥ i` (a level-zero logical
   relation), not the shape of `y`.
4. The route I would try next is to simulate level-one bodies by level-zero bodies. For fixed
   `c₀, g, x`, set `Ψ(e) u w := readScoped (zeroK 0) c₀ (e g x) u w`.
   - Then `readScoped (zeroK 0) c₀ ((algsK 1).b e t g x)` has the same skeleton as
     `readScoped (zeroK 0) Ψ(e) t`. Successors become iterations of `b · t′` versus
     `readScoped · t′`, and leaves become `nodeB e (weaken w)` versus `nodeB Ψ(e) w`.
   - The body strength of the family `Ψ` is free: it is stage 0 of `MultiStrongK` for the tree `e g x`.
   - The missing ingredient is monotonicity. Composing the simulation along iterates needs
     `Ψ(e)` monotone in `u`, which holds only if `c₀` is monotone. The level-zero tests quantify
     over non-monotone extensive bodies.
   - So the replacement I propose is level-zero strength restricted to monotone bodies. The
     consumers (`muK 0`, `pendingK 0 n`, orbit reflection) only use canonical bodies, so this
     restriction should not cost the final step. This is a proposal, not a checked result.
5. A note on the brief's "finite checklist" of the constructors of `pendingK 2 0 .z`:
   - The constructors do not need a checklist. An operator comparison (`pendingK 2 0 .z` above
     `nodeF (seedK 2) .z .z`, already proved for level zero in `ConeDownUnrestrictedPsi2`)
     disposes of them, as `stageRel_nodeF_seedK_le_pendingK` does in the `evalM` engine.
   - The ask-new and ask-old rules in the inbox, with an explicit dominating witness per branch,
     are structural. Any composition of structural rules gives at most an infimum over branches at
     floor 0. That cannot produce the `Ω₂` diagonal, which needs floors rising with `sVal x`.
   - The difficulty is therefore in `.z` (the base diagonal), not in `pendingK`'s constructors.

## Not done

- `Transfer2`, `SStart`, `SNodesB` and `SNodesT` are not proved, and no case of them is refuted.
- `TransferD` for `N ≥ 3` was not attempted, because level 2 did not close.
- I did not prove that level 2 implies `SStart`, so the reduction is one-directional.
