# I1 gain 2: `pdeep` calibrated in the D hierarchy; lower bound `D_ω f0 (0)` (draft)

2026-12-15 · Claude subagent (Lean). Lane after A-R1042 (`I1-GAIN2-FRAME-draft.md`):
"calibrate `pdeep` in the D hierarchy and pin the current lower bound. (1) `Ψ` lifts types
along one `D 1` step: `ptOmegaValue ≥` the least fixed point of `D 1 f0`, and
`ptValue < ptOmegaValue`. (2) `nest m ≈ D_{2^m}`: `⨆ m evq(nest m) ≥` the least common fixed
point of all `D n f0`, and strictness over `ptOmegaValue`. (3) the upper side, if cheap."
Candidate A calibration (component 8).

New files only (`lean/LogicUnity/CrossRepo/`):

| file | lines | content |
|---|---|---|
| `Gain2CalibLift.lean` | 344 | `HeadLifts`, `Twice`, `Dg` is a `GoodOp`, `lv_add`, `lifts_lv_limit`, **`pdeep_lifts`** |
| `Gain2CalibPsi.lean` | 384 | base monotonicity of `veblenWith`/`derivFamily`, `Lv diagonal f0 ≤ Lv Dg (Dg id)`, `Ψ`'s diagonal point, `P1 ≤ ptOmegaValue`, `ptValue < ptOmegaValue` |
| `Gain2CalibUp.lean` | 351 | **`layer_headLifts`** (one layer = one `Up` step), `Tk k = Up^[k] Dg`, **`opLe_D`** (`D k ≤ Tk k`), `fixed_all`, **`deep_le_pdeep`** |
| `Gain2CalibNest.lean` | 396 | spine head maps `H j`, `H_lifts`, closure points `W K`, **`Domega_le_nest`**, **`ptOmegaValue_lt_nest`** |
| `Gain2CalibPosition.lean` | 115 | `D_base_mono`, **`Domega_lt_nextType`**, the summary `gain2_calib_position` |

`lake build LogicUnity.CrossRepo.Gain2CalibPosition` succeeded (4,106 jobs; it covers all
five). No warnings in the new files. No `sorry`, `admit` or `native_decide`. Every printed
theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. No existing file was
edited. Lean was run under `timeout` only. No search or enumeration was run.

Grades: PROVED = kernel-checked here; CONJECTURE = not checked.

## Outcome

Targets 1 and 2 are met. Target 3 (upper side) is not reached; its exact blocking lemma is
stated in §6.

**Best current lower bound (PROVED, `gain2_calib_position`):**

    Wd < P1 ≤ ptOmegaValue < nestValue 2,     ptValue < ptOmegaValue,
    P1 ≤ D_ω f0 (0) ≤ ⨆_m nestValue m ≤ gain 2,
    D_ω f0 (0) < nextType (Λ 1) 0 ≤ Λ 2 0.

Here `P1 = nfp (D 1 f0) 0` is the least fixed point of `D 1 f0` (`P1_least`),
`D_ω f0 (0)` is the least common fixed point of all `D n f0`, `n < ω`
(`DepthHierarchy.depth_omega_least`), and `nestValue m = evq(wrap (copy nil (nest m)))`.
So **gain 2 ≥ D_ω f0 (0)**, which is strictly above every earlier lower bound in this
repository (`Wd = D 1 (Λ 1) 1 < P1 ≤ D_ω f0 (0)`), and still strictly below
`nextType (Λ 1) 0`, so A-R1042's conjecture is not contradicted.

## 1. General laws for head maps (PROVED, `Gain2CalibLift`)

Types and lifting are those of `Gain2NestedLevels` (`Lifts`, `Good`). New notions:

* `HeadLifts B T`: for every fine `L` and good lifter `Y` along `L`, the head `B Y 0` is a
  good lifter along `T L`. `Twice B`: `U (U h) ≤ B U 0 h` for good `U`.
* `hd_headLifts`: every plain head `hd A E` with `x ≤ A x` (any extra reading `E`) lifts
  along `Dg` (the Γ-points over `f0 ∘ L`). This is `lifts_diag` packaged per head map.
* `Dg_goodOp`: `Dg` is a `GoodOp` (`LevelReachOps`): fine to fine, and its points are fixed
  by the base.
* `lv_add`: `Lv T (Lv T L a) b = Lv T L (a+b)` for every `GoodOp T` (additivity of levels).
* `lifts_lv_limit`: the limit law of `Gain2NestedLevels.lifts_limit` for an arbitrary
  `GoodOp` iteration `Lv T L l` (A-R1034 §5 step 1).
* **`pdeep_lifts`**: if `B` lifts along a `GoodOp T` and applies twice, then
  `pdeep τ B` lifts along `L ↦ Lv T L (ω^τ)`. So `ω^τ` trailing per-point chains are
  exactly `ω^τ` steps of `T` (A-R1034 §5 steps 3–4, for every `B`, not only `δ`-heads).

## 2. Target 1: `Ψ` reaches `P1` (PROVED, `Gain2CalibPsi`)

* `derivFamily_le_of_le`, `veblenWith_le_of_le`: common fixed points and Veblen levels are
  monotone in the pointwise base.
* `lvDiag_le_lvDg`: `Lv diagonal f0 β ≤ Lv Dg (Dg id) β` pointwise, every `β`. Hence
  `D1_le`: `D 1 f0 a ≤ Lv Dg (Dg id) (ω^(a+1)) 0`.
* `U μ = pdeep μ dh Y1 0` (`Y1` = two `δ`-heads over `Delta`, a lifter along `Dg id`) lifts
  along `Lv Dg (Dg id) (ω^μ)`. One head over `U μ` is below `Ψ kfop` at every point
  `x > μ` (`U_le_Ψ`).
* **Diagonal point** (A-R1034 §5 step 5): `w = Hier (Ψ kfop) 1 0` is closed over each type
  `Lv Dg (Dg id) (ω^μ) 0`, `μ < w` (`closed_w`), hence under `D 1 f0` (`D1_lt_w`).
* **`P1_le_ptOmegaValue`**: `P1 ≤ w ≤ ptOmegaValue`.
* **`ptValue_lt_ptOmegaValue`**: `ptValue < w`. A depth-3 head over `Xω` at a point
  `x ≥ 3` is below two trailing `δ`-chains, hence below `Ψ kfop x < w`.
  `incr_L1`: `incr L1 [] 0 = 3` is now in Lean (A-R1029's hand computation).
* `Wd_lt_P1`: `Wd = D 1 f0 1 < P1`.

## 3. One layer is one `Up` step (PROVED, `Gain2CalibUp`)

* **`layer_headLifts`**: with `layer B = pv (s ↦ ω^s) B` (A-R1034's reading of a list
  `i + ω^s`), every head map `hd A (layer B)` lifts along `Up T` whenever `B` lifts along
  the `GoodOp T` and applies twice. The closure points of the layer are the diagonal points
  `w = Lv T L w 0`. This is the general law behind "`Ψ` ≈ one `D 1` step" and "each layer
  adds a D-level". It is proved for every `T`, not by a count of syntax.
* `Tk 0 = Dg`, `Tk (k+1) = Up (Tk k)`, all `GoodOp`.
* **`opLe_D`**: `D k F ≤ Tk k G` pointwise whenever `F ≤ G` (`F` calibrated, `G` fine).
  `lv_opLe` lifts such comparisons along transfinite iteration; `g_omega_le_Up` absorbs the
  stride `ω·a` of `Sx` at epsilon points.
* `D_succ_lt`: closure under `Lv (Tk k) (Dg id) (ω^μ) 0`, `μ < w`, gives closure under
  `D (k+1) f0`. `fixed_all`: an epsilon limit closed under `D (k+1) f0` is fixed by every
  `D j f0`, `j ≤ k+1` (`fixed_down`, via the stage-1 projection of `Lv (D j) F`).
* **`deep_le_pdeep`**: a fixed-depth head of depth `c ≤ A σ + τ` is below `τ` trailing
  per-point chains of the plain head `hd A E`, from the threshold `σ` (transfinite
  induction on `c`).

## 4. Target 2: the spines reach `D_ω f0 (0)` (PROVED, `Gain2CalibNest`)

`sp j = rep (req 0 · nil) j (U 1)`, so `nest m = sp (2^m)`; `H j = hq (sp j) []`.

* `H_zero`: `H 0` is the plain head of depth `ω^s`. `H_succ`:
  `H (j+1) = hd A (layer (H j))` (A-R1039's `exq_nest_succ`).
* **`H_lifts`**: `H j` lifts along `Tk j = Up^[j] Dg`. Each spine element is one `Up` step.
* The `δ`-head of `T15` has depth `ω^s·2 = ω^s + ω^s` (`δ_eq`), so it is below one layer
  over `H 0` (`dh_le_layer`, by `deep_le_pdeep`) and below every `H j`, `j ≥ 1`
  (`mle_dh`). This handles the base mismatch between `δ` and the spine's own heads.
* For `K ≥ 1`, the closure `W K` of `H (K+1) Delta 0` at `kfop` is closed over every type
  `Lv (Tk K) (Dg id) (ω^μ) 0`, `μ < W K` (`closed_W`). So it is a common fixed point of
  `D j f0` for all `j ≤ K+1` (`fixed_W`), and `W K ≤ Vh K`, the value of the head with list
  `sp (K+2)`.
* **"`nest m` reads ≈ `D_{2^m}`", lower half, PROVED with a shift of one:** for `m ≥ 2`,
  `nestValue m ≥ W (2^m−2)`, a common fixed point of `D j f0`, `j ≤ 2^m − 1`.
* **`Domega_le_nest`**: `D_ω f0 (0) ≤ ⨆ m nestValue m`.
* **`ptOmegaValue_lt_nest`**: `ptOmegaValue < nestValue 2`. A depth-3 head over the
  `3`-layer stem is below 2, hence strictly below 3, trailing `H 0`-chains, and those are
  below one `H 3`-head (`mle_B0_H`, from `pdeep_add`).

## 5. Position (PROVED, `Gain2CalibPosition`)

* `D_base_mono`: every depth `D a` is monotone in its calibrated base.
* `D_fix_closed`: a point closed over `Λ 1` is a fixed point of every `D a f0`, `a` below
  it (since `f0 ≤ Λ 1 = deriv f0`).
* **`Domega_lt_nextType`**: `D_ω f0 (0) < nextType (Λ 1) 0`.
* `P1_le_Domega`: `P1 ≤ D_ω f0 (0)`.

## 6. Target 3: the upper side (not reached)

Stated precisely (CONJECTURE):

* (A-R1042, sharpened) For every `Step0`-descendant `u` of `block`,
  `(evq u []).val 0 < nextType (Λ 1) 0`. In particular `ptOmegaValue < nextType (Λ 1) 0`
  and `⨆ m nestValue m < nextType (Λ 1) 0`. A-R1042's frame and A-R1039's spine laws give
  each head a natural-number layer count; with `H_lifts`/`opLe_D`, a `j`-layer head lands
  in the `Tk j`-closed points, and `nextType (Λ 1) 0` is closed under every `D a f0`,
  `a < nextType (Λ 1) 0` (`D_fix_closed`).
* (exactness) `ptOmegaValue < P2`, the least fixed point of `D 2 f0`, and
  `⨆ m nestValue m = D_ω f0 (0)` up to a fixed finite number of further `D_ω`-steps.

**Exact blocking lemma.** These upper bounds need a closure lemma for the readings, which
has no analogue yet: *if `w` is a common fixed point of the relevant `D j f0` (or closed
over `Λ 1`), and `Y g`, `g` map ordinals `< w` below `w`, then
`pdeep τ (H j) Y 0 g x < w` for all `τ, x < w`* (and the same for `deepStem`, `hd` and
`Hier`). In other words, `Tk j`-closed points are closed under the `j`-layer head maps.
This is the converse of `layer_headLifts`. It needs a reverse comparison `Tk k ≤ D (k+c)`
(only `D k ≤ Tk k` is proved) and closure of epsilon points under transfinite iteration
`it S (ω^(v+ω^x))` of the stems. With that lemma, `nextType (Λ 1) 0` would bound every
reading via `D_fix_closed`. Not attempted beyond this statement.

## 7. What changed against the earlier informal readings

* A-R1034 §6 "`Ψ` ≈ one `D 1` step": the lower half is PROVED (`P1 ≤ ptOmegaValue`), and
  more generally one layer gives one `Up` step for every base (`layer_headLifts`).
* A-R1039 §3 "`n` layers ≈ `D n`", "`evd` reaches about `D_ω` pointwise": the lower half
  is PROVED for the uniform family itself (`fixed_W`, `Domega_le_nest`), without `evd`.
* A-R1042: frames add nothing. With this lane the uniform spine family is calibrated from
  below at exactly the level `D_ω f0 (0)`. That level is strictly below
  `nextType (Λ 1) 0`, as A-R1042's conjecture predicts.
