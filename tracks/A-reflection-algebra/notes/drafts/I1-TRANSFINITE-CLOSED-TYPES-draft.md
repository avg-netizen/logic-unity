# I1 draft: transfinite closed types, their row-one test, and gain 2 above every level of the head chain

2026-12-14 · Claude subagent (Lean). This continues A-R1013 (`Gain2ClosedTypes*.lean`) and A-R1016 (`ClosedTypesHoward*.lean`). It is a Candidate A calibration result (component 8).

New modules, all built with `lake build`:

* `lean/LogicUnity/CrossRepo/TransfiniteClosedTypes.lean`
* `lean/LogicUnity/CrossRepo/TransfiniteClosedTypesGain.lean`
* `lean/LogicUnity/CrossRepo/TransfiniteClosedTypesReach.lean`

The build covers 4,077 jobs. There is no `sorry` and no `native_decide`. Every theorem listed below depends only on `propext`, `Classical.choice` and `Quot.sound`. No existing file was edited.

Grades:
* PROVED means kernel-checked here.
* CONJECTURE means not checked.

## Outcome against the targets

1. **Transfinite closed types and their reach test: PROVED for every ordinal α.** For every epsilon `a > α`:

   `R₁(a, a^a·(1+α)) ↔ a ∈ range F_α`

   There is also an exact least-point characterization, and a diagonal test at `α = a`.
2. **Gain 2 above transfinite types: PROVED for all α < sup_n Lv_n(0).** Here `Lv_n` is the n-th Veblen-style derivative over `α ↦ F_α(0)`. The witnesses are the existing chain children `d m` of `c12`, so no new descent is needed.
3. **Against BHO: decided for level 1, not decided for the levels n ≥ 2.**
   * Lean proves `Lv_1(0) ≤ towerMinimum 2 < howardThreshold`.
   * For n ≥ 2, the missing lemma is named in §4. On the conjectured reading, every level stays below `towerMinimum 2`. The X-chain route then **cannot** reach BHO.
   * Gain 2 vs BHO stays open both ways.

## 1. The types (PROVED, `TransfiniteClosedTypes`)

The types are defined by `TF 0 = F₀`, and for `α ≠ 0`:

`TF α = enumOrd {w | ∀ β<α, ClosedOver (TF β) w}`

This is a single well-founded definition, with no case split on successor or limit.

* `TF_cal`: every `TF α` is `Calibrates (TF α) (Delta (nxt (TF α)))`, and so it is normal with epsilon values. Unboundedness comes from one operator dominating all earlier depth steps, followed by `closedType_of_hier`.
* `range_TF_succ`: `range F_(α+1) = {ClosedOver F_α}`. `range_TF_limit`: at a limit, the range is the intersection of the earlier ranges. `range_TF_anti`: the ranges are nested.
* `TF_nat`: `TF k = Fk k`, so A-R1013's finite types are the case α = k.
* `f0 α := F_α(0)` is **normal** (`f0_normal`).
* `fixed_iff_mem_range_self`: `F_w(0) = w ↔ w ∈ range F_w`. These are the diagonal points.

## 2. The reach test (PROVED, `TransfiniteClosedTypesReach`)

* `self_next_gen`: this is A-R1016's `self_next` with the hypothesis `M < ω` dropped.
  * The carry needs only `M < a`.
  * The base test is needed only at epsilons above `M`.
  * So the scale method runs with transfinite coefficients. This confirms A-R1016's conjecture in this form.
* **`type_iff`**: for epsilon `a` and α < a, `R₁(a, sp a·(1+α)) ↔ a ∈ range F_α`. The proof is by induction on α:
  * the successor step is `self_next_gen` with `M = 1+α`;
  * the limit step uses continuity of `c ↦ sp a·c`.
* **`diag_iff_opow`**: `R₁(a, a^(a+1)) ↔ F_a(0) = a`.
* `f0_isLeast`: if `α < F_α(0)`, then `F_α(0)` is the least epsilon `x > α` with `R₁(x, x^x·(1+α))`.
* **`Lv_one_isLeast`**: `Lv₁` is the least fixed point of `α ↦ F_α(0)`. It is the least epsilon `x` with `R₁(x, x^(x+1))`.
* `towerMinimum_two_diag`: `F_t(0) = t` for `t = towerMinimum 2`. Consequences:
  * `towerMinimum_two_mem_TF`: `t` is of every type `α ≤ t`;
  * **`Lv_one_le_towerMinimum`** and **`Lv_one_lt_howard`**.

So the types F_α with α < x fill exactly the row-one interval `[x^x, x^(x+1))`, and the diagonal is reached at `x^(x+1)`.

## 3. Gain 2 (PROVED, `TransfiniteClosedTypesGain`)

`Ty h α` (read: h has type α) means `nxt (F_α) ≤ Hier h 1`. The general laws are:

* `closedOver_tail`: `closedType_of_hier` needs the depth step only above a threshold that the iterates pass.
* `Ty_of_steps`: if h dominates the depth steps of every type below α ≠ 0, then h has type α.
* `Ty_X0`: one head lifts type α to type α+1, now for every ordinal.
* `Ty_iter`: let `U ≥ X 0` be a raising transformer that lifts `L γ` to `L(γ+1)`, with L normal. Then its transfinite iterates lift `L γ₀` to `L(γ₀+β)`.
* `diag`: suppose `H x ≥ it U (β+1) h' x` for all `β < x`. This is the point-dependent iteration count that a copy head supplies. Then `w = Hier H 1 s` has three properties:
  * `w > s`;
  * `F(L w)(0) = w`, i.e. w is a fixed point of `f0 ∘ L`;
  * `w ∈ range F_w`.

The levels are `Lv 0 = id` and `Lv (n+1) = deriv (f0 ∘ Lv n)`. So `Lv 1` enumerates the fixed points of `α ↦ F_α(0)`, and for n ≥ 1 `Lv (n+1)` enumerates the fixed points of `Lv n`.

* **`level n`**: the head chain `X n` has two lifting properties:
  * it lifts type 0 to type `Lv n 0`;
  * it lifts type `Lv n γ` to type `Lv n (γ+1)`.

  The proof is by induction on n. `X (n+1) h x = deepStem (δ x) (X n) 0 h x ≥ it (X n) (ω^ω^x) h x`, so `diag` applies with `U = X n`.
* **`Lv_le_y`**: `F_(Lv n 0)(0) ≤ y (n+1)`. Here `y (n+1)` is the value of the chain at 0, and it is bounded by the Step0-descendant `d (n+1)` of `block` (`desc_m`, `ev_desc0_le`).
* **`Lv_lt_gain`**: `F_(Lv n 0)(0) < gain 2` for every n.
* **`TF_lt_gain`**: `F_α(0) < gain 2` for every `α < sup_n Lv n 0`.
* `sup_Lv_le_gain`: `sup_n Lv n 0 ≤ gain 2`.

The mechanism is that each additional stem head moves the chain up one level of Veblen-style diagonalization over the type index:

| Chain head | What it does to the type index |
|---|---|
| `X 0` | adds 1 to the type index |
| `X 1` | reaches the diagonal `F_w(0) = w` |
| `X n` | reaches the fixed points of `Lv (n-1)` |

This corrects A-R1013's guess. It suggested that `X 2` "iterates the type-lift transfinitely". In fact `X 1` already does that, point-dependently.

## 4. Placement against BHO

PROVED:
* `sup_k F_k(0) = F_ω(0) < F_(ω+1)(0) < … < Lv₁ = Lv 1 0 ≤ towerMinimum 2 < howardThreshold`. The equality is immediate from `f0_normal` and `TF_nat`; it is not stated as a separate theorem.
* `Lv₁ < gain 2`.

**Missing lemma (named): the level-n reach test.** For n ≥ 2 and epsilon x:

`R₁(x, x^(x+n)) ↔ x ∈ range (Lv n)`

Lean has the case n = 1 (`diag_iff_opow` together with `mem_range_Lv`). For n ≥ 2 it needs closure types over `Lv (n-1)`. In row-one terms these are reaches `x^(x+n-1)·(1+β)`. That means self contexts with the point-dependent coefficient `M = b^(n-1)`, but `selfContexts` admits only a constant `M`. Generalizing `selfContexts` and `self_base_carry` to `X b = sp b·b^m·M + …` is the next step.

CONJECTURE, given that lemma:
* `Lv n 0` is the least epsilon reaching `x^(x+n)`.
* `sup_n Lv n 0` is the least epsilon reaching `x^(x+ω)`.
* All of these are `≤ towerMinimum 2`, because `x^(x+ω) ≪ ω^ω^(x^ω)`. They are therefore `< BHO`.

So the head chains `X n`, which are the children `d m` of `c12`, give lower bounds that stay below `towerMinimum 2`. They cannot show gain 2 ≥ BHO.

A BHO lower bound would need a different family of descendants of `block`, one whose stems iterate faster than `ω^ω^x` per head. Such a family would have to realize row-one reaches up to `ε_(x+1)`, which is `howard_iff_level_one`. An upper bound for gain 2, on the other hand, would need a bound on *all* Step0 descendants, not only on this chain. Neither is attempted here. Qi's `r(p_BO) = ψ(Ω_ω)` remains open on this side.
