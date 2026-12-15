# I1 draft: the level-n reach test, the reach of x^(x+ω), and the head-chain levels below BHO

2026-12-14 · Claude subagent (Lean). This continues A-R1016 (`ClosedTypesHoward*.lean`) and A-R1018 (`TransfiniteClosedTypes*.lean`). It is a Candidate A calibration result (component 8).

New modules, all built with `lake build LogicUnity.CrossRepo.LevelReach` (4,082 jobs):

* `lean/LogicUnity/CrossRepo/LevelReachScale.lean`: the powers `a^(a+k)` as scales
* `lean/LogicUnity/CrossRepo/LevelReachHead.lean`: heads, prefixes, and the reflection step with a prefix
* `lean/LogicUnity/CrossRepo/LevelReachCarry.lean`: the depth-zero carry above heads, and closure above a head
* `lean/LogicUnity/CrossRepo/LevelReachOps.lean`: the level operators on normal functions
* `lean/LogicUnity/CrossRepo/LevelReach.lean`: the main theorems

The modules contain no `sorry`, no `admit` and no `native_decide`. Every theorem listed below depends only on `propext`, `Classical.choice` and `Quot.sound`. No existing file was edited.

Grades:
* PROVED means kernel-checked here.
* CONJECTURE means not checked.

## Outcome against the targets

1. **Level-n reach test: PROVED, in corrected form.** The test asked for, `R₁(x, x^(x+n)) ↔ x ∈ range (Lv n)`, is **false for every n ≥ 2** (`Lv_not_reach`, PROVED). The correct test is
   `R₁(a, a^(a+n)) ↔ a ∈ range (Λ n)` for every n and every epsilon `a` (`level_iff`).
   Here `Λ 1 = Lv 1` (`Λ_one`), and `Lv (n+2) 0 < Λ (n+2) 0` (`Lv_lt_Λ`).
2. **x^(x+ω) and BHO: PROVED.**
   * `Λ n 0` is the least epsilon reaching `x^(x+n)` (`Λ_isLeast`).
   * `sup_n Λ n 0` is the least epsilon reaching `x^(x+ω)` (`omega_isLeast`).
   * `sup_n Lv n 0 ≤ sup_n Λ n 0 ≤ towerMinimum 2 < howardThreshold` (`sup_Lv_le_towerMinimum`, `sup_Λ_lt_howard`, `sup_Lv_lt_howard`).

   So the descendant family `d m` of `block` used for `sup_Lv_le_gain` stays below BHO.
3. **Bound on all head chains: not done.** A CONJECTURE and the lemma it needs are given in §5.

## 1. Why `Lv n` is the wrong level for n ≥ 2

The reach test above a context `X` with test `Φ` behaves as follows (all PROVED as `unit_iff` and its uses):

| Added on top of `X` | Test |
|---|---|
| `a^a·γ` | `nextType` iterated γ times over `Φ` (closure types; `TF` when `X = 0`) |
| `a^(a+1)·γ` | `Lift 1` iterated γ times, where `Lift 1 Ψ` is the diagonal of the closure-type hierarchy over `Ψ` |
| `a^(a+n+1)·γ` | `Lift (n+1)` iterated γ times, where `Lift (n+1) Ψ` is the diagonal of the `Lift n`-hierarchy over `Ψ` |

So `Λ (n+1) = Lift (n+1) (Λ n)`.

Take level 2. It is the diagonal of transfinitely iterated `Lift 1` starting at `Λ 1`. Its points are all closed over `Λ 1`, i.e. `D 0 Λ₁ w = w`, which makes them fixed points of `deriv Λ₁`.

`Lv 2 = deriv (f0 ∘ Lv 1)` only asks for fixed points of `Lv 1 = Λ 1`. So `Lv 2 0 ≤ deriv Λ₁ 0 < Λ 2 0`, and the same argument works at every n ≥ 2.

A-R1018's guess took "the next level" to be "fixed points of the previous level". The row-one coefficient of `a^(a+n)` actually runs a whole closure-type hierarchy over the previous level.

## 2. The Lean development

**Scales (`LevelReachScale`).**
* `Pn k a = ω^(ks a + a·k) = a^(a+k)` (`Pn_eq`); `Pn 0 = sp`, and `Pn (k+1) a = Pn k a · a`.
* `Pn (k+1) a` is a growth step over `Pn k a` with step `ω^a`. Its exact cap is `Pn (k+1) a + a`.
* `Pn_trace` gives markers forcing every additive copy to transport `Pn k`, by induction from `sp_trace` via `rowOne_growth_forces_lower_bound`.
* `kn_head` gives a band term for `kn k a + e`.
* Together these make `nScale k`, a `PowerScale` for `Pn k`. `Pn_coeff_buffer_iff` makes the buffer of a coefficient greater than 1 free.

**Point-dependent coefficients (`LevelReachHead`, `LevelReachCarry`).**
* A *head* `H = [(k₁,γ₁),…]` has strictly decreasing levels and constant coefficients. Its value is `hv H b = Σ Pn kᵢ b·γᵢ = b^b·(b^(k₁)·γ₁+…)`, so the coefficient of `b^b` depends on the point `b`.
* Single-coefficient self contexts `sp b·b^m·M` are not enough. Already at n = 2 the contexts `a^(a+1)·γ + a^a·δ + …` occur, so heads with several terms are needed.
* `PreTrace`: what a prefix above a scale must supply, namely markers that transport it from below and band terms for the prefix followed by anything smaller. `preTrace_list` shows every head above level `k` is such a prefix.
* `pre_scale_succ`: `scale_coefficient_succ_of_room` with a prefix.
* `headChart`, `head_base_carry`: the source chart and the depth-zero carry above `hv H b + sumL L b`. The last term of the head is the scale; the rest is the prefix. A lone `Pn k b` gets its first `tc k` multiples of the source free (2 for k = 0, 1 for k ≥ 1).
* `headContexts`: an instance of `TransfiniteCarry.Contexts`. It generalizes A-R1016's `selfContexts`, which is the case `H = [(0,M)]`.
* `unit0`: `R₁(a, hv H a + a^a) ↔ ∀ δ<a, D δ F a = a`.

**Operators (`LevelReachOps`).**
* `Fine` means normal with epsilon values, which already gives calibration.
* `GoodOp S` means `S` preserves `Fine` and every point of `S f` is a fixed point of `f`.
* For a good `S`, `OpusA4.Lv S f` has nested ranges, and `γ ↦ Lv S f γ 0` is normal. `Up S f = deriv` of that map enumerates the diagonal points `w ∈ range (Lv S f w)`. `Up S` is again good.
* `Lift 0 = nextType` and `Lift (n+1) = Up (Lift n)`.
* `lv_nextType_F0` gives `Lv nextType F₀ = TF`.

**Main (`LevelReach`).**
* `unit_iff` is proved by induction on n. The step is `TransfiniteCarry.rangeChart` over the coefficient of `a^(a+n)`, with contexts `H ++ [(n,c)]`.
* `level_iff` is the same argument with `X = 0`. The base case `n = 0` is `type_iff`.
* `towerMinimum_two_mem_Λ` holds because `a^(a+n) < ω^ω^(a^ω)`.

## 3. Placement

PROVED:
* `Λ 1 = Lv 1` as functions, and `Lv (n+2) 0 < Λ (n+2) 0` for every n.
* `sup_n Lv n 0 ≤ sup_n Λ n 0 ≤ towerMinimum 2 < howardThreshold`.
* `sup_n Lv n 0 ≤ gain 2` (A-R1018).

The `X n` chain lower bound therefore cannot reach BHO. Whether `gain 2 ≥ sup_n Λ n 0` holds is open, and so is gain 2 vs BHO in both directions.

## 4. What the chain can and cannot see (CONJECTURE)

The `level` law of `TransfiniteClosedTypesGain` moves types only along `TF`, i.e. closure types over `F₀`. `X 1` lifts type `Lv 1 γ` to `Lv 1 (γ+1)`. Reaching `Λ 2` instead needs closure types over `Λ 1`, `TB(Λ₁) 1`, and nothing in `X 2 = deepStem (δ x) (X 1) 0` supplies a closure step over the new base.

CONJECTURE: `y (n+1) < Λ 2 0` for every n, i.e. the whole chain stays below level 2 of the reach test.

## 5. Lemma the upper-bound lane would need (CONJECTURE, not attempted)

An upper-bound form of `level`. If `Hier h 1 ≤ nxt (TF α)`, meaning `h` has type at most α, then `Hier (X n h) 1 ≤ nxt (TF (Lv n (α+1)))`, or the analogous statement with `Λ`.

For a bound on all Step0 descendants, the needed statement is that every stem head realizes at most one `Lift`-step of the row-one reach test. In row-one terms: a descendant evaluating at `s` reaches at most `s^(s+n)` for the head depth `n`. This is not attempted here, so the work does not overlap with the `Gain2Upper*` lane.
