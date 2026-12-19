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

## Addendum, 2026-12-18 23:26 CST (round 2, claim `2026-12-18-2310-claude-lane-cone-down-close.md`)

**Outcome: level 2 is not closed.** I built no new module this round: nothing I could prove
would have closed the target or settled it. I am stopping under neither of the two conditions in
the brief. The argument below shows what new input is missing; it is checked only in part (see
point 4). The rest of this addendum explains why I stopped.

1. **No cheaper target exists.** `ConeBuchholzExactLevels.index_level_eq_bPsi 2` gives
   `L 2 = bPsi 2 (capN 2) 0`, which is Buchholz's `ψ₀(ε_{Ω₂+1})` exactly. So nothing below that
   value can serve as the target. On the engine's route (`stepB_levelN_of_top_psiN_bridge`), the
   level-zero strength needed is exactly `ψ₁(capN 2)`. Below that, the hull-gap upgrade
   (`multiStrongK_upgrade_omegaN_top`) does not fire. The existing lower bounds
   (`psiN 2 1 (psiN 2 1 0 + Ω₁·ω^ω)`, `ConeDownUnrestrictedPsi2`) are far from this threshold.

2. **What the transfer really asks** (paper reasoning; the inputs are existing Lean theorems).
   - Let `Y := nodeF (pendingK 1 1) .z .z`.
   - `level_one_input` with `strongExtK_reflect_at` (taking `k = 1, n = 0, x = .z`) shows that
     `evalM 1 Y` is a `capN 2`-reflecting point.
   - So the level-one height of `Y` is already at least `ψ₁(capN 2)`, as soon as it exceeds `Ω₁`.
   - Level 2 follows if `Y` is *honest*: `strM 2 0 Y ≥ evalM 1 Y`. Then `TopBridge 2 2` follows as
     in `ConeDownLaneSTower.topBridge_two_two_of_sLiftG`'s last step, via
     `stageRel_nodeF_pendingK_le_succ`.
   - Every route I examined has to establish this honesty in some form: `SStart`, `SNodesB`/`T`,
     a GoodU-style shift past `Ω₂`, the monotone simulation of round 1, or a direct notation
     induction.

3. **Why honesty does not follow from the repo's interfaces.**
   - Honesty is closed under `.z`, `.s` and `.lim` (`multiStrongK_succ`,
     `multiStrongK_lim_branch`).
   - It fails at `Ω₁`-branching `.ask 0` nodes whose branch heights cross a threshold. Even
     monotone threshold families are cut down at floor 0: `ConeDownTransfer2.strM_mono_threshold_bound`.
   - For an `.ask 0 h` node, honesty at floor 0 needs a hull-sensitive condition: for every
     closure point `a < Ω₁` and every `u < evalM 1 (.ask 0 h)` in the hull at `a`, some branch
     `z` with `ht z < a` has `evalM 1 (h z) > u`.
   - Checking that condition for the asks inside `Y` needs the *two-sided* level-one heights of
     the canonical branch trees, written as hull terms in `ht z`. Those trees are
     `nodeI d (weaken x)` and the inner-algebra branches of `pendingK 2 0 .z`.
   - The repo has only one side of each. The engine gives lower bounds in `evalM 1`. The Up
     machinery (`ConeUpUnaryPsiN.InTree`) gives upper bounds that charge `Ω₂` per collapse, and
     those are too coarse to decide the hull condition.

4. **Black-box transfer is impossible (paper argument, one step unchecked).**
   - Take `T' := .ask (oldSlot 0) F` with `F z := if A ≤ ht z then pendingK 2 0 .z else .z`.
   - `T'` has the same level-one strength `capN 2` as `pendingK 2 0 .z`. This follows by
     domination through `evalFold_ask` and `evalM 1`'s sup-inf, and is easy to check.
   - Its collapse `readScoped (zeroK 1) (muK 1) T' (pendingK 1 0) .z` agrees with
     `Z := zeroK 1 (muK 1) (pendingK 1 0) .z` at every level-zero input below `A`. This is the
     mechanism of `strM_mono_threshold_bound`.
   - So its level-zero strength `t` satisfies `psiN 2 0 t ≤ A_Z`, where `A_Z` is the height of
     `Z`'s level-zero orbit.
   - The unchecked step is an upper bound `A_Z < psiN 2 0 (psiN 2 1 (capN 2))`. The existing Up
     bounds are too coarse to give it, and it is the only part not checked.
   - Granting it, no proof of `Transfer2` (or `SStart`) can use `pendingK 2 0 .z` only through its
     level-one strength. It must use the regularity of the tree's `Ω₁`-branching.

5. **The missing input.** There are two candidates.
   - **(a) A regular-tree semantics for level one.** This means three things:
     - a class `Reg ⊆ Tree (sig 1)` whose `.ask 0` nodes are monotone and free of thresholds
       (in the hull sense of point 3);
     - closure of `Reg` under the canonical operators (`algsK 1/2` with requests, `nodeI/F/B`,
       `seedK`, `muK`, `zeroK`, `readScoped (zeroK 1)`);
     - the honesty theorem `y ∈ Reg → strM 2 0 y ≥ evalM 1 y`.
     Closure requires exact level-one heights of the canonical branches. That is a two-sided
     calibration of the level-one algebra like the one done for `gain 2`
     (`Gain2SvoCollapse` / `Gain2SvoExact`, several thousand lines), carried out one level up.
   - **(b) Equivalently, a proof of the measured iteration laws `SNodesB`/`SNodesT` on
     `(Ω₁, Ω₂)`.** Their successor and `.ask` steps need the same regularity, and upper bounds on
     `strM`, which the repo lacks.
   - Either one is a new layer comparable in size to the existing Down engine (about 20k lines).
     Whether to commission it is a decision for the programme, not something one more lane round
     can settle.

Not done this round: no new Lean module, no refutation, and the step in point 4 is not checked.
`TransferD` for `N ≥ 3` was not attempted.

## Addendum, 2026-12-18 23:34 CST (round 3, resumed claim): design check of the honesty layer, and hand-off

I re-claimed the lane at 23:25 CST and worked out the layer before writing Lean. **No module was
built.** The design check turned up obstacles that change what the layer is, so I am recording
them and releasing the claim rather than building something that would not be used.

### 1. The unchecked step of the black-box counterexample: not cheap, still unchecked

The step needs `A_Z < psiN 2 0 (psiN 2 1 (capN 2))`, where `A_Z` is the height of the level-zero
orbit of `Z = zeroK 1 (muK 1) (pendingK 1 0) .z`.

- Every bound the Up machinery (`ConeUpUnaryPsiN.InTree`, `reflectC_*`) produces has the form
  `psiN 2 0 (x)` with `x` containing `ω^(baseN 2 + …)` terms (see `γBound`). Any such `x` is above
  `Ω₂`, and `Ω₂ > psiN 2 1 (capN 2)`.
- Since `psiN 2 0` is monotone, every such bound is at least `psiN 2 0 (psiN 2 1 (capN 2))`. So the
  Up machinery cannot give the inequality.
- Using the stronger consequence (upgrade to `Ω₂`, then `towerK`) does not rescue it: the tower
  wraps `D` in `nodeF (seedK 1) .z`, which reads `D` at climbing inputs, and the stall argument
  breaks.
- So the step needs an exact level-one calibration of `Z`. That is the same layer as the honesty
  theorem itself. It remains unchecked.

### 2. "Honesty on a regular class" is not a separate, generic layer for this `MultiStrongK`

The test bodies in `MultiStrongK` range over arbitrary `ExtC` bodies, which need not be monotone.
That shapes what any honesty argument can look like.

- **Monotone branch families are the wrong condition.** A `stageRel 0` comparison of
  `h z` with `h x` for `ht z ≤ ht x` works only when `x` extends `z` (extensivity alone
  suffices). For trees of different shape it needs monotone bodies, and the tests do not provide
  them. So a `Reg` class defined by "monotone `.ask 0` nodes" does not support an honesty
  induction.
- **The correct ask rule already exists and needs no monotonicity.** It is the family diagonal
  `ConeDownTransfer2.multiStrongK_ask_new_diag`: at input `x`, a root ask *is* its branch `h x`,
  so `.ask h` inherits the *family* strength of the branch families `{h x | ht x ≥ r}`. Floor 0
  then needs a hull join over `r` (continuity), which is exactly where threshold families fail.
- **So honesty must be stated for families**, with a family measure `νF` and a join `J` at asks.
  Family strength is closed under succ, projection, `MTest.join` and *finite* unions. Finite
  unions follow by pigeonhole on cofinal witnesses at the `BaseK` level; I checked this on paper,
  not in Lean.
- With those rules, "`νF` is honest" is not a theorem to be proved separately. It is
  `MultiStrongKF` together with its closure rules. All the content moves into showing
  `νF({Y}) ≥ ψ₁(capN 2)`.

### 3. Where the content actually sits

Showing `νF({Y}) ≥ ψ₁(capN 2)` means rerunning the level-one engine with `νF` (asks evaluated by
the floor-join `J`) in place of `evalM 1`.

- The engine's `SchemeK.ask` step (pick a branch attaining an infimum) does not hold for `J`.
- So `nodesK` at level one has to be reproved with floor profiles `r ↦ νF{branches above r}`,
  using `interpolate_gen` to commute `J` with `bill`. This is a family version of the level-one
  engine: `startK`, `nodesK_stageT`, `boostK`, `towerK` and the `pendingK` comparisons.
- Alternatively, keep `evalM 1` and add continuity of every `.ask 0` node of `Y`. That needs
  two-sided level-one heights, as hull terms in `ht x`, of the outputs of the level-two collapse
  `readScoped (zeroK 1) · (pendingK 2 0 .z)`. That is an exact calibration at the scale of
  `ψ₁(ε_{Ω₂+1})`, not at the `gain 2` (single-cardinal, `SVO_Ω`) scale of
  `Gain2SvoCollapse`/`Gain2SvoExact`.
- Even the simplest canonical level-one tree, `pendingK 1 0 .z`, is the collapse of a level-two
  tree (`singleHead .z`). So no part of `Y` can be calibrated without handling a level-two collapse.

### 4. Hand-off for a fresh lane

- **Built:** `ConeDownLaneSTower.lean` (A-R1612). It gives `SStart → L 2 < H 5` and
  `SNodesB/T → SStart`.
- **Reductions recorded:** level 2 follows from `strM 2 0 Y ≥ ψ₁(capN 2)`, and so from the
  honesty of `Y = nodeF (pendingK 1 1) .z .z`.
- **Next lemma, the cheapest real step:** union closure,
  `MultiStrongKF 2 0 _ p t P₁ → MultiStrongKF 2 0 _ p t P₂ → MultiStrongKF 2 0 _ p t (P₁ ∪ P₂)`.
  Prove it by pigeonhole at `BaseK`, then lift through `LiftK`, `extBodiesK`, `stage0` and
  `promoteK`. Then a floor-indexed family succ rule (copy `ConeDownTransfer2.multiStrongK_succ`
  with floor `q`).
- **Then the real work:** a family-indexed `nodesK_stageT` at level one, whose index families are
  graded by `νF` with floor profiles. Its ask case uses `multiStrongK_ask_new_diag` plus a hull
  join through `interpolate_gen`. That is the step I expect to be hard, and I have not checked
  that it closes.
- **Plan in order:**
  1. the `νF`/`J` definitions and the union/succ/join rules;
  2. the family `nodesK` at level one;
  3. `startK` for `νF` (the `Ω₂` diagonal over level-one inputs graded by `νF`);
  4. `boostK`/`towerK`;
  5. the `pendingK 2 0 .z` comparison at level one under `νF`;
  6. orbit reflection to get `νF({Y}) ≥ ψ₁(capN 2)`;
  7. `ConeDownLaneSTower`'s final step.
- **Size:** comparable to `ConeDownStepA`/`StepB`/`CrossLevelBridge` together.

Claim released at 23:35 CST.
