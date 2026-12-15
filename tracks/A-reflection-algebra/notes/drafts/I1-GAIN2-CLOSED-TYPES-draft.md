# I1 gain 2: every closed type F_k lies below gain 2 (draft)

2026-12-14 · Claude subagent (Lean), lane "gain 2 through all closed types". Continues
A-R1011. New files only:
`lean/LogicUnity/CrossRepo/Gain2ClosedTypes.lean` (4,070 jobs) and
`lean/LogicUnity/CrossRepo/Gain2ClosedTypesHoward.lean` (4,071 jobs), both built with
`lake build`. No `sorry`, no `native_decide`; every reported theorem depends only on
`propext, Classical.choice, Quot.sound`.

Grades: PROVED = kernel-checked here. CONJECTURE = not checked.

## Outcome against the targets

1. Hierarchy of closed types with general laws: **PROVED**.
2. F_k(0) ≤ gain 2 for every k: **PROVED**, with no new descent. The witness is
   A-R1008's `c13 = d 1`, the second child of the copy leaf. So sup_k F_k(0) < gain 2,
   strictly.
3. Comparison with `howardThreshold`: **not decided**. Lean proves the type-0 instance
   (`howardThreshold` is a point of type F₀) and reduces the comparison sup_k F_k(0) ≤
   howardThreshold to one missing lemma family (§3).

## 1. The closed types (PROVED, `Gain2ClosedTypes`)

`ClosedOver f w :⇔ ω^w = w ∧ ∀ i < w, D i f w = w`; `nextType f = enumOrd {w | ClosedOver f w}`;
`Fk 0 = F₀`, `Fk (k+1) = nextType (Fk k)`; `nxt f s` is the least point of `range f` above `s`.

* `closedType_of_hier`: for calibrated `(f, g)` and any expansive `h` with
  `supE (ω^x) g x ≤ h x` for all `x > 0`, `Hier h 1 s` (the supremum of the `h`-iterates
  from `s`) is above `s` and is `ClosedOver f`. This is A-R1011's `closed1_sup`, made
  general. It gives closure under sups (`closedOver_sSup`) and unboundedness
  (`closedOver_unbounded`).
* `cal_F k : Calibrates (Fk k) (Delta (nxt (Fk k)))`. So every `Fk k` is normal and
  positive, and its fixed points are epsilon numbers. The transfer step is
  `nextType_cal`: `Calibrates f g → Calibrates (nextType f) (Delta (nxt (nextType f)))`,
  via `calibrate_next`.
* `range_Fk_one`: `range (Fk 1) = Closed1` (A-R1011's type).
* `Fk_lt_succ`: `x < Fk (k+1) b → Fk k x < Fk (k+1) b`. Also `Fk_succ_fixed`,
  `range_succ_subset`, and `Fk_zero_strictMono` (k ↦ F_k(0) is strictly increasing).

## 2. Gain 2 above every F_k (PROVED)

Take `T = X 0`, the single point-dependent copy head over `k' = req 0 (unit nil nil) nil`
(A-R1011, increment δ(x) ≥ x). Put `hs j = T^j kfop`.

* **Why one head lifts one type** (`step_le`). A copy head over `Delta` sees its
  operator only through `Delta h`: `deepStem a Delta 0 = lit (ω^a)` and
  `lit α (Delta h) = lit α h` (`deepStem_lit`, `lit_delta`). Also
  `Delta h ≥ Hier h 1`. So if `Hier h 1 ≥ nxt F_j`, then op-monotonicity (`deepStem_le`)
  and `lit_E` give `T h x ≥ deepStem x Δ 0 (nxt F_j) x = supE (ω^x) (Δ (nxt F_j)) x`.
  This is the least point above x that every `D i F_j`, `i < ω^x`, fixes.
* **Invariant** (`inv`): `nxt (Fk j) ≤ Hier (hs j) 1` for all j. Base: `Hier OM 1 = nxt F₀`.
  Step: `step_le`, then `closedType_of_hier`.
* `F_le_hs`: `F_j(0) ≤ nxt F_j(0) ≤ Hier (hs j) 1 0 = Δ(hs j)(0) ≤ T(hs j)(0)`.
* `hs_le_y`: one more head, `X 1 = copy (copy nil k') k'`, has stem
  `deepStem (δ 0) (X 0) 0 ≥ cp (X 0) 0`. At 0 this iterates `T` ω times on `kfop`, so
  `hs j 0 ≤ y 1` for every j.
* **`F_le_gain k : Fk k 0 ≤ gain 2`**. **`sup_F_lt_gain : ⨆ k, Fk k 0 < gain 2`**, from
  y 1 < y 2 ≤ gain 2. `sup_F_le_ev_c13`: the supremum is at most `ev c13`.

The uniform induction does not break at any k. The conjectured mechanism ("nested live
heads") is not what lifts the type. A single head applied to an operator already lifts
it by one type, and nesting heads in the *stem* (`X 1`) iterates that lift ω times.
A-R1011's chain was a slower route to the k = 1 case.

## 3. Against `howardThreshold` (BHO via Wilken, cited in A-R239)

PROVED (`Gain2ClosedTypesHoward`):
* `reach_mem_range_F0`: every epsilon x with `Q 1 x (ε_(x+1))` is in `range F₀`. The
  proof goes through x^x < ε_(x+1), `rowOne_between` and `self_power_iff`.
* `howard_mem_range_F0`: `howardThreshold` is a point of type F₀.
* `sup_F_le_howard_of`: if for every k, `ω^x = x ∧ Q 1 x (ε_(x+1)) → x ∈ range (Fk k)`,
  then `⨆ k, F_k(0) ≤ howardThreshold`.

**Missing lemma (named).** The k ≥ 1 instances of that hypothesis. Concretely, one
needs a first-row reach test for `ClosedOver (Fk k)`, the analogue of
`TransfiniteContexts.self_power_iff` (which covers k = 0 at the reach a^a): some
explicit t_k(a) ≤ ε_(a+1) with `Q 1 a (t_k a) → ClosedOver (Fk k) a`. The rows side in
Lean currently describes reaches only up to a^a (`power_iff`, `self_power_iff`). Nothing
in Lean bounds `howardThreshold` above by the closed types, so the reverse direction is
also open.

CONJECTURE (standard reading, A-R1007/A-R1011): F_k(0) ≈ ψ(Ω^(Ω^Ω·(k+1))), so
sup_k F_k(0) ≈ ψ(Ω^Ω^(Ω+1)) < BHO. On that reading the hypothesis of
`sup_F_le_howard_of` holds, and this lane's bound is still below BHO. It does **not**
decide whether gain 2 crosses BHO. The witness `c13` is only the second child, and
`y n` for n ≥ 2 nests further: `X (n+1)` iterates `X n` ω^ω^s times in its stem.

## 4. Next (CONJECTURE)

* `X 2` iterates `X 1` and so iterates the type-lift transfinitely. A natural next law
  is gain 2 ≥ F_α(0) for transfinite type indices α. This needs `Fk` indexed by
  ordinals (limit types = common ranges), plus a version of `inv` for stems `X n`.
  The same `lit_delta` absorption and `closedType_of_hier` should carry it.
* For the BHO decision: prove the first-row reach test for `ClosedOver F₀` (k = 1)
  beyond a^a. That is the decisive missing pattern-side lemma.
