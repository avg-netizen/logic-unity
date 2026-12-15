# I1 gain 2: the reverse comparison `Up^[k] Dg ≤ deriv ∘ D k`, upper types, and where the evq cap stands (draft)

2026-12-15 · Claude subagent (Lean). Lane after A-R1046 (`I1-GAIN2-CALIB-draft.md`):
"prove the cap. (1) the reverse comparison `Up^[k] Dg ≤ D (k+c)`; (2) closure of the relevant
fixed points under the j-layer head maps and under `it S`; (3) `evq_desc0_cap`: every evq value of
a Step0 descendant of `blockRoot` is below `nextType (Λ 1) 0`." Candidate A calibration
(component 8).

**This is about a cap on the valuation `evq`, not an upper bound for gain 2.** `evq` is
sub-lawful (`evq ≤ rank`), so a cap on `evq` would only say that the evq method cannot certify
more than `nextType (Λ 1) 0`. Gain 2 itself stays bounded above only by ω₁ (A-R1041).

New files only (`lean/LogicUnity/CrossRepo/`):

| file | lines | content |
|---|---|---|
| `Gain2CapCompare.lean` | 378 | `Dh a = deriv ∘ D a` is a good operator; **`lv_Dh_le`**, **`Up_Dh_le`**, `Cmp`/`lv_cmp`/`up_cmp`, **`Tk_le_Dh`**, **`lv_Tk_lt`**, **`fix_D_iff_closed_Tk`**, `closed_Tk`, `Tk_fixed`, `mem_range_Tk`, `nextType_closed_Tk` |
| `Gain2CapIter.lean` | 305 | `cal_lt`, `Dom`, **`it_dom`**, **`it_closed`**, `it_closed_depth`, **`supE_lt_closed`**, upper types `UTy`, `UTy_step` (from `HeadDom`), `UTy_cap`, **`UTy_sup`**, **`nxt_TF_limit`**, **`it_UTy`**, **`it_point_cap`** |

`lake build LogicUnity.CrossRepo.Gain2CapIter` succeeded (4,108 jobs, both modules), with no
warnings in the new files. No `sorry`, `admit` or `native_decide`. Every printed theorem depends
only on `propext`, `Classical.choice`, `Quot.sound`. No existing file was edited. Lean was run
under `timeout` only. No search or enumeration was run.

Grades: PROVED = kernel-checked here; CONJECTURE = not checked.

## Outcome

* Target 1 is **PROVED**, in a sharper form than asked: `Up^[k] Dg` lies between depth `k` and
  the fixed points of depth `k`. With fixed points the constant is `c = 1`, and it is exact.
* Target 2 is **PROVED on the function side**: closure under every level of `k` layers. On the
  stem side, closure under the transfinite iteration `it S` is also PROVED, in two forms. What
  is still missing is the head-map half: the upper duals of `hd_headLifts`, `pdeep_lifts` and
  `layer_headLifts`, stated in §5.
* Target 3 (`evq_desc0_cap`) is **not reached** and stays CONJECTURE. Its exact blocking lemma
  is in §5.

## 1. The reverse comparison (PROVED, `Gain2CapCompare`)

`Dh a F := deriv (D a F)` enumerates the fixed points of depth `a`. It is a `GoodOp`
(`Dh_goodOp`): its values are epsilon numbers, and they are fixed by `F` (`Good.down`).

* `deriv_le_lv_omega`: `deriv (D a M) ≤ Lv (D a) M ω`. The common fixed points of the finite
  iterates are fixed points of `D a M`.
* **`lv_Dh_le`**: `Lv (Dh a) F β ≤ Lv (D a) F (ω*β)` pointwise, for every `β`. The successor
  step uses `D_base_mono`, monotonicity of `deriv`, and `lv_omega_le`
  (`Lv S (Lv S F b) ω ≤ Lv S F (b+ω)`). The limit step compares common fixed points of a
  subfamily.
* `g_Dh_le`: `g (Dh a) F ≤ D (a+1) F`. **`Up_Dh_le`**: `Up (Dh a) F ≤ Dh (a+1) F`. So one
  `Up` step over depth `a` costs exactly one depth.
* `Cmp Q T S`: `T G ≤ S F` whenever `G ≤ F` and `G` has the range-closed property `Q`.
  **`lv_cmp`** and **`up_cmp`** show that comparisons lift to all levels and through `Up`, for
  arbitrary good operators.
* **`Tk_le_Dh`**: `Tk k G ≤ Dh k F` pointwise, whenever `G ≤ F` (both fine) and `f0` fixes the
  points of `G`.

Together with A-R1046's `opLe_D` this gives the sandwich

    D k F ≤ Up^[k] Dg G ≤ deriv (D k F')        (suitable bases),

so `k` layers over the Γ-operator sit between depth `k` and its fixed-point enumeration.

Fixed-point form:

* **`lv_Tk_lt`**: let `w` be an epsilon number with `D (k+1) f0 w = w`. Then
  `Lv (Tk k) (Dg id) β x < w` for all `β, x < w`. Its proof goes through `lv_Tk_le`:
  `Lv (Tk k) (Dg id) β ≤ Lv (D k) f0 (ω*(1+β))`. That step uses `Dg id = Dh 0 f0`,
  `Dh 0 ≤ Dh k` (from `fix_D_zero`), `lv_add` and `Sx_fixed_iff`.
* **`fix_D_iff_closed_Tk`**: for an epsilon number `w`,
  `D (k+1) f0 w = w ↔ ∀ μ < w, Lv (Tk k) (Dg id) (ω^μ) 0 < w`. The direction ⇐ is A-R1046's
  `D_succ_lt`; the direction ⇒ is new. **So `k` layers over the Γ-operator are exactly depth
  `k+1` at epsilon points.** This answers the brief's `c` (`c = 1`).
* `closed_Tk`, `Tk_fixed`, `mem_range_Tk`, **`nextType_closed_Tk`**: any `w` closed over `Λ 1`,
  in particular `nextType (Λ 1) 0`, is closed under every level `β < w` of every `Tk k (Dg id)`.
  Such a `w` is fixed by `Tk k (Dg id)` and lies in the range of `Tk (k+1) (Dg id)`.

## 2. Closure under the transfinite iteration of dominated stems (PROVED, `Gain2CapIter`)

* `cal_lt`: if `g` is calibrated by `f` and `f z = z`, then `g t < z` for every `t < z`.
* `Dom Y T` means `Y h ≤ T h'` whenever `h ≤ h'` and `h'` is expansive. **`it_dom`**:
  domination passes to every transfinite iterate.
* **`it_closed`**: let `(S, T)` be a good pair (`OpusA4.Good`) with `g` calibrated by `f`, and
  let `Y` be dominated by `T`. Then every fixed point of `Lv S f a` is closed under `it Y a h`
  for every `h ≤ g`. The proof is `it_dom`, then `stgG_le_wrk`, then `calibrationG`.
  `it_closed_joint` and `it_closed_depth` give the corresponding statement for every fixed point
  `z` of `D (k+1) f` and stems dominated by `E k`: `z` is closed under `it Y i h` for every
  `i < z`. This covers point-dependent counts.
* **`supE_lt_closed`**: a point closed over `f` is closed under the depth diagonal
  `supE l g`, `l < z` (by `E_mono`).

## 3. Upper types (PROVED, `Gain2CapIter`)

This is the dual of A-R1018's `Ty`: `UTy h α :⇔ ∀ s, Hier h 1 s ≤ nxt (TF α) s`. In words,
every point of type `α` is closed under `h` (`UTy_of_closed`, and `UTy_closed` for expansive
`h`). `UTy_le`: `h ≤ Delta (nxt (TF α))`.

* **`UTy_sup`** (limit law): a pointwise supremum of operators of upper types `≤ β` has upper
  type `β+1`.
* **`nxt_TF_limit`**: `nxt (TF l) t = ⨆_{β<l} nxt (TF β) t` at limit `l`. So the `+1` of
  `UTy_sup` cannot be dropped: a supremum can reach the next point of the limit type exactly.
  **The upper dual of `lifts_limit` must therefore pay one type per limit.** This is a real
  asymmetry with the lower theory, which pays nothing at limits.
* **`it_UTy`** (iteration law): if `Y` raises upper types by at most one (`ULift Y`) and raises,
  then `it Y i h` has upper type `α + ω*i + 1`.
* **`it_point_cap`**: a point `w` closed over `Λ 1` is closed under `t ↦ it Y (c t) h t`
  whenever `c t < w`. This includes the copy-head count `ω^(v+ω^t)`, for `Y` an upper lifter
  and `h` of upper type `α < w`. (The proof uses `mem_TF_of_closed`: such a `w` is a point of
  every type `α ≤ w`, since `f0 w = w`.)
* `UTy_step`: a transformer dominated by the depth diagonal (`HeadDom Y`:
  `Y h x ≤ supE (ω^(x+1)) g x` for `h ≤ g`, `g` calibrated) raises upper types by at most one.
  **`HeadDom` is a hypothesis here.** No instance is proved.

## 4. Why the brief's blocking lemma splits into two scales

There are two scales.

* **Inner scale (types `TF α`).** At this scale a stem is iterated (`it`, `Hier`, `Delta`).
  §2–§3 handle it: iterations cost `ω*i + 1` types, and limits cost one type.
* **Outer scale (closure sets `range N`, `N` fine).** At this scale heads, `pdeep` and layers
  act, through the functions `L`, `Dg L`, `Lv T L β`, `Up T L` of the lower theory. §1 handles
  the function side.

The two scales meet at one point. A depth-0 copy head over an operator of upper type `α` reads
`it Y (ω^(v+ω^t))` at the point `t`. Its closure set is not of the form `range (TF β)`: it
contains the points `z > α` with `f0 z = z` (by the computation behind `it_point_cap`). So the
upper notion that is stable under heads is "closed at every point of `range N`", with `N`
running over the outer functions. That is exactly the dual of `Lifts`/`HeadLifts`, where types
are `TF (L γ)` and lifting follows `L`.

## 5. Exact blocking lemma for target 3 (CONJECTURE)

Write `UClosed h N :⇔ ∀ z ∈ range N, ∀ t < z, h t < z`, and say that `Y` upper-lifts along a
fine `L` when `UTy h (L γ) → UTy (Y h) (L (γ+1))`, with the `+1`-at-limits schedule of §3. Then
the needed laws are the upper duals of A-R1046's lower laws:

* **(U-head)**, dual of `hd_headLifts`. If `Y` upper-lifts along `L`, then the plain head
  `hd A E Y 0` upper-lifts along `Dg L`, up to a fixed finite shift. This holds whenever `A s`
  and the extra reading `E` are bounded at the point (`A s < ω^(s+1)`). The depth-0 case over an
  inner-scale lifter is `it_point_cap`. The remaining work is the chain structure of
  `deepStem (A s)` at a point-dependent depth.
* **(U-pdeep)**, dual of `pdeep_lifts`. `pdeep τ B` upper-lifts along `Lv T L (ω^τ + 1)`. The
  `+1` comes from `UTy_sup`.
* **(U-layer)**, dual of `layer_headLifts` (this is the brief's "converse"). `hd A (layer B)`
  upper-lifts along `Up T` up to a finite shift. The function-side input is now available:
  `Up_Dh_le`, `Tk_le_Dh` and `lv_Tk_lt` show that a point closed under depth `k+1` is closed
  under every `Up^[k] Dg` level.

With these three laws the cap would follow. A-R1039's spine law (`Move.spine`, `Lim.spine`)
and A-R1042's `exq_le_blind`/`frozen_collapse` give every head of a Step0 descendant a
natural-number layer count `j`. By (U-layer) the readings then upper-lift along `Tk j`-levels.
By `nextType_closed_Tk` together with `UTy_cap`, every such reading is closed at
`w = nextType (Λ 1) 0`, so `(evq u []).val 0 < w`.

Of the three, (U-head) is the first unproved lemma. It needs upper bounds for `deepStem` and
`pStem` at a point-dependent depth, and the repository has none: every existing `deepStem`
bound is a lower bound or a self-comparison (`deepStem_le`).

## 6. What changed against A-R1046

* A-R1046 §6 named the blocking lemma "converse of `layer_headLifts`, needing `Tk k ≤ D (k+c)`
  and closure under `it S`". Both named ingredients are now PROVED: `Tk_le_Dh` and
  `fix_D_iff_closed_Tk` give `c = 1`, exactly, and `it_closed`/`it_UTy`/`it_point_cap` give
  closure under `it S`. The converse itself still needs the three head-map laws of §5.
* New structural fact: upper types pay one type at each limit (`UTy_sup`, sharp by
  `nxt_TF_limit`). Lower types pay nothing there. Any proof of (U-pdeep)/(U-layer) must carry
  this schedule.
