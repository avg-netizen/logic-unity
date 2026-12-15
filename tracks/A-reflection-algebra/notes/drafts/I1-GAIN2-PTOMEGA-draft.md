# I1 gain 2: transfinite per-point head counts (`evq`), sub-lawful (draft)

2026-12-14 · Claude subagent (Lean). Lane: "define the next valuation after A-R1029's `evp`
(read a head whose list has value `i + ω^v` as `ω^v` trailing per-point chains), prove it
sub-lawful, find a witness where it exceeds `evp`, and target `gain 2 ≥ nextType (Λ 1) 0`".
Continues A-R1029 (`I1-GAIN2-PTRANK-draft.md`, `Gain2PtRank*`). Candidate A calibration
(component 8).

New files only (`lean/LogicUnity/CrossRepo/`):

| file | lines | content |
|---|---|---|
| `Gain2PtOmegaDeep.lean` | 349 | head maps, `pdeep`, `hd`, `pv`, their general laws |
| `Gain2PtOmegaValue.lean` | 181 | `evq`/`exq` (mutual), `exps`, lift invariance |
| `Gain2PtOmegaInv.lean` | 113 | regularity invariant (`XInv`) |
| `Gain2PtOmegaMove.lean` | 342 | move law (inequality) |
| `Gain2PtOmegaLimit.lean` | 411 | limit law, `evq_subLawful`, `evq_le_rank` |
| `Gain2PtOmegaWitness.lean` | 158 | `T15` under `evq`, `ptOmegaValue ≤ gain 2` |

`lake build LogicUnity.CrossRepo.Gain2PtOmegaWitness` succeeded (4,100 jobs; covers all
six). No `sorry`, `admit` or `native_decide`. Every printed theorem depends only on
`propext, Classical.choice, Quot.sound`. No existing file was edited.

Grades: PROVED = kernel-checked here; CONJECTURE = not checked.

## Outcome

* **PROVED (general law): a sub-lawful valuation with transfinite, point-dependent head
  counts.** `evq_subLawful`, `evq_le_rank`: `(evq t []).val 0 ≤ rank t` for every scoped
  root term `t`.
* **PROVED (witness):** `gain 2 ≥ ptOmegaValue ≥ ptValue`, where
  `ptOmegaValue = deepStem (incr L1 [] 0) Ψ 0 kfop 0` and
  `Ψ g s = pdeep (ω^s) dh Delta 0 g s`: at the point `s`, `ω^s` trailing per-point chains
  of `δ`-heads. A-R1029's reading was `Xω = pdeep 1 dh` (one chain). `Xω ≤ Ψ` pointwise
  (`Xω_le_Ψ`).
* **Not reached: `gain 2 ≥ nextType (Λ 1) 0`.** Strictness `ptValue < ptOmegaValue` and
  any calibration of `ptOmegaValue` against the `D` hierarchy are **not** proved (§5).
  §6 explains why `T15` under `evq` is expected to stay far below `nextType (Λ 1) 0`.

## 1. The stem calculus (PROVED, `Gain2PtOmegaDeep`)

A **head map** `M : Transformer → (O → O) → Transformer` sends a base stem and a count to
the stem of a copy head over them.

* `RS Y`: regular stem (raises, `TGood`, `TRefl`, `TReg`).
* `MLe σ M M'`: maps compare from `σ` on regular arguments.
* `RMap M`: regular head map (regular to regular, `MLe`-monotone, and one head over `Y`
  lies above `Y`: `dom`).
* `WMap E`: weakly regular extra reading. It may be `0`.

`pdeep τ B` iterates a head map transfinitely **per point**:

* `pdeep 0 B = B`;
* `pdeep (τ+1) B S V = sup_n` of the `n`-fold chains `X ↦ pdeep τ B X 0` (`pit`). Each
  inner head is read at its own point.
* limits are suprema.

So `pdeep 1 (pStem A) = ptStem A`, A-R1027's per-point copy-leaf reading.

General laws:

* `pdeep_rmap`: `pdeep τ B` is a regular head map.
* `pdeep_mono`, `pdeep_lt_succ`: monotone in `τ` at each point.
* `pdeep_push`: continuous along suprema of `τ`.
* `pdeep_le`: monotone in the map and in `τ`.
* **`pdeep_add`**: `pdeep (a + c) B ≤ pdeep c (pdeep a B)`. Trailing counts compose.
* `hd A E = mx (pStem A) E`: a plain head plus an extra reading. `hd_rmap`, `hd_le`,
  `hd_ge_left/right`.
* `pv c B`: `pdeep` with the count `c s` read at the point. `pv_wmap`, `pv_le`.

## 2. The valuation `evq` (PROVED definitions, `Gain2PtOmegaValue`)

`evq` is `ev` except at copy heads. `stem (copy b k) = hq k ρ (stem b) (val b)`, where
`hq k ρ = hd (incq k ρ) (exq k ρ)`. The extra reading of a list is:

    exq (node i k') ρ  = pv (s ↦ ω^(val_0 k' at ρ++[s]))        (hq i ρ)
    exq (req c i k') ρ = pv (s ↦ ω^(val_{look c} k' at ρ++[s])) (hq i ρ)
    exq _ = 0

So a list of value `i + ω^v` is read as `ω^v` trailing per-point chains whose base is the
**full** reading of a head with list `i`, its own extra reading included. `evq` and `exq`
are defined by mutual structural recursion. A-R1029's prefix reading is the case `v = 0`
with a plain base.

Lift invariance: `evq_lift`, `exq_lift` (mutual).

## 3. The invariant replacing "the prefix is unchanged"

* **Moves** (`Move.evq_le`, PROVED). The prefix `i` is inert, because moves act under it.
  The trailing count does not drop at actual frames: the Items clause of `MvLe` carries
  `exq t ≤ exq u` at the actual frames.
  * The law is an **inequality**. `unit0` turns `unit i nil` (no extra reading) into
    `node i i`. The pairs `om`/`kf` create heads over `node nil L`.
  * Sub-lawfulness needs only `≤`.
  * The exact invariant: *the prefix is fixed, and the trailing count read at actual
    frames is non-decreasing.*
* **Limits** (`lim_le`, PROVED, all zones and all frames).
  * List congruence: continuity of `v ↦ ω^v` and `pdeep_push`.
  * List leaves (`nodeLeaf`/`reqLeaf`), the key step (`rep_exq`). The parent
    `i + ω^(v+1)` is read as `ω^(v+1)` chains over `i`. Child `n` is `i + ω^v·n`, whose
    prefix is `i + ω^v·(n−1)` and is read recursively. Then `ω^v·n` chains `≤` `ω^v`
    chains of `ω^v·(n−1)` chains (`pdeep_add`), and the child's base `hq` dominates
    those, by induction.
  * `copyLeaf`: the parent's extra reading `pdeep 1 (hq k)` is exactly the supremum of the
    children's stems (`rep_copy_stem`). The plain part is `copyLeaf_ge`.
  * This is why bases must be the full recursive reading. A one-level prefix with a plain
    base fails the `nodeLeaf` law: per-point bases exceed frozen ones, which is the wrong
    direction.
* **Regularity** (`inv`, PROVED). `XInv k`: `exq k ρ` is a `WMap`, monotone in the frames.
  Hence `hq_reg`: every `hq k ρ` is an `RMap`.

## 4. Witness (PROVED, `Gain2PtOmegaWitness`)

* `exq L1 [] = pv (s ↦ ω^s) (hq k' [])`. The trailing `ω^s` is "`ω^s` trailing leaves",
  read per point.
* `inner_ge`: `Ψ ≤` the inner head's stem.
* `ptOmegaValue_le_evq`, **`ptOmegaValue_le_gain_two`**, `evq_desc0_le`.
* `ptValue_le_ptOmegaValue`.

## 5. Calibration (not proved)

The lifting route would be:

1. Generalize `Gain2NestedLevels.lifts_limit` to any family of levels that approach a
   limit level at `0` and at successors and fix its values.
2. `Dg` is a `GoodOp`.
3. Additivity `Lv Dg (Lv Dg L a) b = Lv Dg L (a+b)`.
4. Then `pdeep τ dh U 0` lifts along `Lv Dg L (ω^τ)`.
5. A `diag_point` argument for `Ψ` would make its closure points fixed by
   `γ ↦ Lv Dg id γ 0`, i.e. (after relating `Lv Dg` to `Lv diagonal f0`, cf. `Gm_eq_Gam`)
   fixed points of `D 1 f0`.

None of this is in Lean. The size estimate is several hundred lines.

CONJECTURE: `ptOmegaValue ≥` the least fixed point of `D 1 f0`, hence
`> D 1 (Λ 1) 1 = Wd` with room to spare.

## 6. Why `T15` under `evq` does not reach `nextType (Λ 1) 0` (CONJECTURE, the failing point)

These head-to-type correspondences are informal readings, not proved here.

* One `δ`-head (depth `≥` the point) corresponds to one diagonal (`lifts_diag`).
* `Ψ` (count `ω^s ≥ s` at the point) corresponds to one `D 1` step.
* Nested point-reading prefixes would add `D` levels. A list
  `req 0 (req 0 … k' nil …) nil` of nesting depth `d` is read as `d` nested `pdeep (ω^s)`
  layers, roughly `D d`.
* `nextType (Λ 1) 0` needs `D i` for **every** `i < w` at the fixed point `w`. That is a
  `D`-index read at the point.
* In `T15` the trailing `ω^s` is frozen once the frame's list is materialized. Afterwards
  the list's material is fixed syntax, so nested reading equals linear reading
  (`pdeep_add` is then an equality). `evq` is therefore honest on `T15`, and `T15` gives
  about one `D 1` step plus `ω` diagonals.

The failing requirement: a descendant whose prefix-spine nesting of point-reading lists
grows with the point. The `reqLeaf` limit `req 0 i (node nil nil) ↦` depth-`2^m` nests
gives `D_{2^m}` children, so `sup ≈ D_ω` in rank, but still a constant depth. No such
descendant is known. Deciding whether one exists among the `Step0`-descendants of `block`
is the next lower-side question.

## 7. Position

* PROVED: `Wd < ptValue ≤ ptOmegaValue ≤ gain 2`. `evq ≤ rank` on all scoped root terms.
  This is a strictly more general lower-bound tool than `evp`: it reads transfinite,
  point-dependent counts with recursive bases.
* Open:
  * `ptValue < ptOmegaValue` (strictness);
  * calibration of `ptOmegaValue` against `D 1`;
  * an upper bound for `ptValue` (A-R1029's `ptValue < nextType (Λ 1) 0`; not attempted,
    since no upper-bound semantics exists here);
  * `gain 2` vs `nextType (Λ 1) 0`, `Λ 2 0`, BHO.
