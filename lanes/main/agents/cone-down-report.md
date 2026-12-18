# CONE Down (`O ≤ Bheight`): report of the Opus subagent, 2026-12-18

Claim: `_Inbox/gemini/logic-unity/claims/2026-12-18-1622-opus-cone-down.md`.
Outcome: **(a) not reached.** One new module states the remaining half of `B = O` exactly, proves it
equivalent to the named rank statement, puts a checked limit on the lane's sufficient condition, and
shows that the first open case (level 2) comes down to one strength transfer across one collapse.
That transfer is the obstruction. It is stated as a Lean `Prop` and is **not proved**.

## Files

- `lean/LogicUnity/CrossRepo/ConeDownOpusObstruction.lean` (new, about 180 lines). It imports
  `ConeDownStrMVeblen`, `ConeUpBuchholzBound` and `ConeBuchholzLevels`. Built with
  `lanes/main/lb.sh ConeDownOpusObstruction`: 0 errors, 0 warnings, no `sorry`, no `native_decide`,
  no axioms declared. Every `#print axioms` line shows `[propext, Classical.choice, Quot.sound]`.
- This report.

Notation: `L n := index (level n)`, `H m := height (fundamentalTree m)`, `Down := O ≤ Bheight`.

## Theorems proved [Lean]

Namespace `LogicUnity.CrossRepo.ConeDownOpusObstruction`.

| Name | Statement |
|---|---|
| `mass_L` | `mass (L n) = L n` |
| `lt_height_iff_lt_gain` | `L n < H m ↔ L n < fundamentalGain m` |
| `down_iff_all_levels` | `Down ↔ ∀ n, ∃ m, L n < H m` |
| `down_iff_levels` | **`Down ↔ ∀ n, 2 ≤ n → ∃ m, L n < H m`** (the exact remaining statement; it mentions only native objects) |
| `down_iff_bo` | `Down ↔ HasRankRaw Named.bo O` |
| `TopBridge N n hN` (def) | the lane's condition `MultiStrongK N 0 _ (psiN N (N-1) (capN N)) (pendingK 1 n .z)` |
| `topBridge_level` | `TopBridge N n → L N < H (n+3)` |
| `down_of_topBridge` | `(∀ N ≥ 2, ∃ n, TopBridge N n) → Down` |
| `topBridge_depth` | `TopBridge N n → N ≤ 2^(n+4)` |
| `not_topBridge_of_large` | `2^(n+4) < N → ¬ TopBridge N n` |
| `level_one_input` | `MultiStrongK 2 1 _ (capN 2) (pendingK 2 0 .z)` |
| `TransferAt N k hk` (def) | `∀ n γ, MultiStrongK N (k+1) _ γ (pendingK (k+2) n .z) → MultiStrongK N k _ (psiN N (k+1) γ) (pendingK (k+1) (n+1) .z)` |
| `Transfer2` (def) | the single instance of `TransferAt 2 0` at `n = 0`, `γ = capN 2` |
| `transfer2_of_transferAt` | `TransferAt 2 0 → Transfer2` |
| `transfer2_iff_topBridge` | `Transfer2 ↔ TopBridge 2 1` |
| `level_two_of_transfer` | `Transfer2 → L 2 < H 4` |
| `topBridge_two_iff_strM` | `TopBridge 2 n ↔ psiN 2 1 (capN 2) ≤ strM 2 0 _ (pendingK 1 n .z)` |

### How they are proved

- **Equivalences.** `O = ⨆ n, L n` (`level_sup`) and `Bheight = ⨆ m, H m`, so `Down` holds exactly
  when every `L n` lies below some `H m`. Levels 0 and 1 lie below `fundamentalGain 0`
  (`ConeBuchholzLevels`). Strict comparisons move between gains and heights because each `L n` is an
  epsilon number: `mass (L n) = ω^(ω^(L n)) = L n`. `down_iff_bo` combines `Bheight_le_O` with
  `bo_iff_height`.
- **Depth.** The lane's `stepB_levelN_of_top_psiN_bridge` gives `L N < fundamentalGain (n+3)`.
  The Up bound gives `H (n+3) < L (2^(n+4)+1)`. Since `L` is strictly increasing, `N ≤ 2^(n+4)`.
- **Level-one input.** This is `ConeDownStrMVeblen.multiStrongK_pendingK_phiStep` at `k = 1, n = 0`,
  together with `phiStep 1 (ΩN 2) = ε_(ΩN 2 + 1) = capN 2`.
- **Level 2 from `Transfer2`.** `Transfer2` applied to `level_one_input` is `TopBridge 2 1`. Then use
  `topBridge_level`.

## The obstruction, stated exactly

1. **What is left of `B = O`** [Lean, `down_iff_levels`]: `∀ n ≥ 2, ∃ m, L n < H m`.
2. **First open case, `n = 2`** [Lean]: `Transfer2` implies `L 2 < H 4`. Its premise is already proved
   (`level_one_input`). Its conclusion is the lane's bridge at `N = 2`. Equivalently, `pendingK 1 1 .z`
   has full level-zero strength: `psiN 2 1 (capN 2) ≤ strM 2 0 _ (pendingK 1 1 .z)`.

   Unfolded, `pendingK 1 1 .z = readScoped (zeroK 1) (muK 1) (pendingK 2 0 .z) (pendingK 1 0) .z`
   (`pendingK_succ`). So the whole level-2 gap is one claim: a level-two tree of level-one strength
   `capN 2`, collapsed once by `readScoped (zeroK 1)`, gives a level-one tree whose level-zero strength
   is `ψ₁(capN 2)`. This is Buchholz's `|D₁T| = ψ₁(|T|)`, read through the lane's strength tests.
3. **Why it is hard** [paper, building on the lane's Lean counterexamples]:
   - The level-one analysis that proves `level_one_input` measures trees by `evalM 1`.
   - Level-zero strength is not monotone in `evalM 1`. The lane proved this:
     `ConeDownStrMVeblen.exists_tree_not_multiStrongK_evalM` and
     `ConeDownFamilyMuTower.exists_evalM_eq_strM_eq_zero`. A tree that asks the newest slot twice and
     compares the two answers has large `evalM 1` and zero strength.
   - So `Transfer2` cannot come from the existing level-one engine by changing the measure. The engine's
     `.ask` step (`nodesK`, old slot 0 at level 1) is checked for arbitrary counter trees, and
     `ConeDownCrossLevelBridge.not_baseK_pointwise_diagonal` shows that step fails when `strM` replaces
     `evalM 1`.
   - What is missing is a coupled two-level semantics, with two parts:
     - a class of honest (answer-monotone) `Tree (sig 1)`, closed under `algsK 1`, `muK 1`, `zeroK 1`
       and `readScoped (zeroK 1)`, that contains `.z`, `weaken x` and the reply lifts;
     - the level-one test rerun with `strM 2 0` as its measure on that class.
   - There are also no structural `succ` / `lim` / `ask`-new rules for the multi-stage `MultiStrongK`.
     Only the single-stage `StrongK` has them (`ConeDownBuchholzInterp.strongK_succ`, `strongK_lim`,
     `strongK_ask_new`). Those rules would be the base of the honest-class induction.
4. **Do I believe `Transfer2`?** Yes, as a statement about these specific trees: the trees built by the
   operator algebra have answer-monotone branches, and `|D₁T| = ψ₁(|T|)` holds in Buchholz's setting for
   such trees. **But I have not proved it, and the theorems above are conditional on it.** No uniform
   lower bound reaching a new cut level was proved.

## On `N ≥ 3` (a caution about the lane's reduction) [paper]

`down_of_topBridge` reduces `Down` to `TopBridge N n` for every `N`, and `topBridge_depth` shows that
`n` must grow at least like `log₂ N - 4`.

For `N ≥ 3`, `TopBridge` asks a **level-one** tree for **level-zero** strength `ψ_{N-1}(capN N) > Ω₂`.
In the lane's rules, a level-zero strength rises above `Ω₂` only through the gap upgrades
(`multiStrongK_upgrade_omegaN_iter`). The rules `+1`, countable sup, `+Ω₁`, `t ↦ t + ω^t`, `ε`-step and
`nfp` all stay below `Ω₂` when they start below it.

The chain that mirrors Buchholz's `D_k ∘ D_{k+1}` is `TransferAt N k` for `k = N-2, …, 0`. It starts from
level-`(N-1)` strength `capN N`, which is free from `multiStrongK_pendingK_phiStep`. At level 0 it gives
only the nested strength `ψ₁(ψ₂(…ψ_{N-1}(capN N)))`, which is below `Ω₂`. In the unenriched hull
`[baseN N] / fsN N 0`, that nested value does not reflect terms such as `ψ₂(0)` or `Ω_N·2`. So the
`TransferAt` chain does **not** imply `TopBridge` for `N ≥ 3`; after the top step the strengths fall off.

Two ways to go on:

- **Strength-preserving descent:** full strength `Ω_N` passes from level `k+1` to level `k`. I could not
  make this plausible from the native sizes.
- **The enriched system** `psiD` / `nestD` / `constD` from `ConeDownUniformLower`. Its
  `collapse_absorption_level` makes nested collapses absorb (that is why `capN N` and the factor `N+1`
  appear there). Its sufficient condition `cone_down_of_nestD_reflect` is stated about heights alone.

I recommend the second. The `N ≥ 3` version of `TransferAt` should be stated over the enriched hull
`fsD N k`. This is an analysis, not a theorem.

I also checked whether `B = O` could simply be false, for example with every gain below level 2. A
naive estimate in which a level-one tree collapses to `ψ₀` of its own size points that way. The known
value `gain 2 = ψ_S(SVO above Ω)`, which is about `ψ₀(Ω₂^{Ω₂^ω})` in Buchholz's notation, contradicts
that estimate, because the type-3 functionals at level 0 already contribute an `Ω₂`. The Up proof is
consistent with this: `reflectC_readScoped` charges `ω^(baseN N + e)` per collapse. I found no
refutation. My expectation, unchecked, is `L (n+1) < gain (n+2) < L (n+2)`: one cardinal per context.

## Errors or inaccuracies found

- **Lane memo `2026-12-18-0955`:** it says the bridge reduces Down "to a single canonical ordinal bridge".
  It is one statement per `N`, and each needs depth `n ≥ log₂ N - 4` [Lean, `topBridge_depth`].
- **Lane memos `0955` and `1449`:** they propose crossing to `psiN 2 1 (capN 2)` by "tracking a second
  ordinal from the `Tree (sig (k+2))` argument" for all `N` alike. At `N = 2` that is exactly `Transfer2`
  [Lean equivalence]. For `N ≥ 3` the same transfer does not reach `TopBridge` (previous section). This is
  not an error in any checked theorem.
- **Note `A-R1582`:** the theorem list for `ConeBuchholzExactLevels` repeats its names twice. Cosmetic.
- **The brief:** nothing wrong found. Its reading of Down (`∀ n ≥ 2, ∃ m, L_n < H_m`) is now a Lean
  equivalence.

## Next step

Prove `Transfer2`, i.e. `MultiStrongK 2 0 _ (psiN 2 1 (capN 2)) (pendingK 1 1 .z)`, by these steps:

1. Prove multi-stage versions of `strongK_succ`, `strongK_lim` and `strongK_ask_new` for `MultiStrongK`
   (`stageT`), at level 0 only.
2. Define an honest class `Hon ⊆ Tree (sig 1)`: `.z`, `.s`, `.lim`, and `.ask 0 f` where `f` is monotone
   in `height` of the answer, with strength `D + height x`. Prove that `Hon` is closed under `algsK 1`,
   `nodeF`/`nodeB` at level 1, `muK 1`, `zeroK 1` and `readScoped (zeroK 1) c t` for every
   `t : Tree (sig 2)` whose slot-1 asks are honest.
3. Rerun the level-one `TestK 2 1` with measure `strM 2 0` on `Hon` instead of `evalM 1`. The `.ask` step
   is then exactly the `ask_new` rule of step 1.
4. Read off `Transfer2` from `level_one_input`. That gives `L 2 < H 4`, the first new cut level.

Only after that, decide the `N ≥ 3` formulation in the enriched hull (`fsD`, `nestD`) and generalize
steps 1–3 uniformly in `k`.
