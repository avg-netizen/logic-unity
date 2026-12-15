# Draft: the realized-domain version of the moving obstruction

2026-12-15 · Claude subagent (Lean), Component 4 / Candidate A, follow-up to A-R1068.
Lean: `lean/LogicUnity/CrossRepo/AppMovingRealized.lean`, `AppMovingRealizedEscape.lean`,
`AppMovingRealizedSplit.lean`. I ran `lake build` on these three modules only (3,678 jobs).
Every printed declaration uses only `propext`, `Classical.choice` and `Quot.sound`. There is
no `sorry` and no `native_decide`. One `decide` checks a concrete pattern's syntax. No
existing file was edited.

## Outcome in one paragraph

The realized-domain reduction is **proved**, and so is the exact numeric form of what remains.
Raw rank existence only needs the moving order to be well-founded on *realizable* states. A
realizable state is one that carries `Realized S P` for some valid `P`. On these states the
dichotomy splits into a transported-cap half and a same-cap half. The same-cap half is exactly
`NumLess` on the set `RealKey` of realized keys. A realized key has a combinatorial necessary
condition: **the 2-adic valuation of a realized reverse depth is the critical point of the cap
word, and that critical point is a chart pin, so it is `≤ κ₁` or `≥` the stage pivot.**
The dyadic copies of realized caps satisfy this condition, so the transported-cap half is
absorbed again. Write `ValBlock` for `NumLess` being well-founded on valuation keys. One
statement then suffices: **total F + `ValBlock` ⇒ ∀ P, Valid P → Ranked P**, and
`SameCapBlock ⇒ ValBlock`. `ValBlock` splits exactly into two independent blocks, a high
family and a low family. Well-foundedness itself is **not** proved. The route through the fixed
region fails on the realized domain: realized keys outside `Fixed` exist at every stage.

## 1. Realized-domain reduction  [PROVED]

* `Realizable S := ∃ P, Nonempty (Realized S P)`; `RState H r` = realizable states with `Under r`;
  `RBelow r` = `Below` on `RState H r`. Realizable states are closed under `next`/`future`.
* `general_rank_of_realized_wf`: `(∀ r, WellFounded (RBelow r)) → ∀ P, Valid P → Ranked P`.
  The proof is the induction of `raw_accessibility`. That induction only follows `lift_raw`
  targets, and those carry `Realized` witnesses and stay `Under r` (`under_below`).
* `realized_wf_of_two`: on `RState H r`, well-foundedness of `CapLT` and of `SameCapLess`
  implies `WellFounded (RBelow r)`. This is `obstruction_dichotomy` applied to a chain of
  realizable states, whose subsequences and tails are still realizable.

## 2. Exact numeric form on realized keys  [PROVED]

* `RealKey H r x := ∃ S, Under r S ∧ Realizable S ∧ key S = x`.
* `realizedSameCap_wf_iff`: same-cap well-foundedness on `RState H r` holds **iff** `NumLess` is
  well-founded on `RealKey H r`. Both directions are proved, so this neither weakens nor
  strengthens the target.
* `RealizedBlock H := ∀ r, WF (NumLess on RealKey H r)`. `general_rank_of_realized`: realized
  `CapLT` well-foundedness on every rail, together with `RealizedBlock`, gives raw rank existence.
* `realKey_transport`: realized keys are closed under transport,
  `(n,k,d) ↦ (n+e, topIter, depthIter)`.

## 3. Realized keys, combinatorially  [PROVED]

* **`pow_dvd_depth_iff`** (every capped state): for `t ≤ top`, `2^t ∣ depth C ↔ t ≤ crit C.word`.
  So the 2-adic valuation of the reverse depth *is* the cap word's critical point. This follows
  from `eval_dvd`, `sig_zero` and `canonical_critical_read`.
* `realized_pivot_lt`: a realized top is strictly above the stage pivot. The top is
  `pins (len+1)`, `len ≥ 2`, and `pins 2 = κ_{n+2} = pivot n`.
* `realized_crit` / `realized_crit_eq`: the cap word is critical at `pins (head of last row)`.
  Since pins 0, 1, 2 are `κ₀, κ₁, pivot`, the critical point is `κ₀`, `κ₁` or `≥ pivot`. It is
  never strictly between `κ₁` and the pivot.
* `ValKey H r x` := `Admissible ∧ pivot < top ∧ (2^(κ₁+1) ∣ d → 2^pivot ∣ d)`.
  `realKey_valKey : RealKey ⊆ ValKey`. Here `κ₁ = F(1) = 1`.
* `dyadic_valKey`, `capLT_realized_of_valBlock`: the dyadic copy
  `(n, railCap (r+1) n, 2^top)` of a realized rail-r cap is a rail-(r+1) valuation key. So
  `ValBlock` on rail r+1 gives realized `CapLT` well-foundedness on rail r.
* **`general_rank_of_valBlock`, `general_rank_of_F_and_valBlock`**:
  `ValBlock (leveled_of_F h) → ∀ P, Valid P → Ranked P`. `valBlock_of_sameCapBlock`: `SameCapBlock → ValBlock`.
  `realizedBlock_of_valBlock`: `ValBlock → RealizedBlock`.

## 4. Fixed region does not cover realized keys  [PROVED]

`AppMovingRealizedEscape.realized_escape`: the pattern `escapePat = base ++ [(2,3,4)/1]` is valid
(checked by `decide` on its syntax). By `escape_crit`, every realization of it has its cap word
critical exactly at the pivot. Hence for **every stage n** some realizable rail-2 state has
`2^pivot ∣ depth`, so its depth is at least `2^pivot`, its top is above the pivot, and its key is
`¬ Fixed`. The suggested route "realized depths stay where `depthMap` is the identity" is
therefore false. `acc_of_fixed` handles only part of the realized domain.

## 5. The split, and the exact remaining statement  [PROVED / CONJECTURE]

`AppMovingRealizedSplit`: `topIter_add`, `depthIter_add`, `depthIter_lt_pow` and
`depthIter_strictMono` give **`numLess_trans`**: `NumLess` is transitive on admissible keys.
With the general lemma `wf_union` (a transitive relation is well-founded on A ∪ B if it is on A
and on B), this gives **`valBlock_iff_split`**:

```
ValBlock H ↔ (∀ r, WF NumLess on HighKey H r) ∧ (∀ r, WF NumLess on LowKey H r)
HighKey = ValKey ∧ 2^(pivot n) ∣ d          -- crit of cap word ≥ pivot; contains all dyadic copies (branch (i))
LowKey  = ValKey ∧ ¬ 2^(κ₁+1) ∣ d           -- d odd or 2·odd; crit of cap word ∈ {κ₀, κ₁}
```

Both families are transport-invariant, by hand: the valuation transports as a critical point
(`crit (t·w) = act t (crit w)`), with points below the pivot fixed and points at or above it
sent to at least the next pivot. This is not stated in Lean.

**Remaining statement (CONJECTURE, open):** for each rail r, `NumLess` is well-founded on
`HighKey H r` and on `LowKey H r`, at `H = leveled_of_F h`. Together these give raw rank
existence under total F. It is not known whether `ValBlock` is strictly weaker than
`SameCapBlock`. I tried to push an arbitrary admissible descent into the odd family by
`d ↦ d` or `d+1`, and it fails exactly when `d_{i+1} = depthIter(d_i) − 1`.

Further necessary conditions, by hand and not in Lean. The cap word also sends a pin `p` to the
top (`w(θ b) = θ(len+1)`). By `period_at_image`, `2^p` is then the period of row `2^top − d` in
`A_top`, and `p` is again a pin (`κ₀`, `κ₁` or `≥ pivot`). This is a second valuation-type
filter on realized keys. It is not used above.

## What this does not do

It does not prove well-foundedness on realized keys, and it does not give a realized
counterexample. General rank existence under total F is **not** reached. It now rests on
`ValBlock`, which is implied by `SameCapBlock` and equivalent to the high and low blocks
together.
