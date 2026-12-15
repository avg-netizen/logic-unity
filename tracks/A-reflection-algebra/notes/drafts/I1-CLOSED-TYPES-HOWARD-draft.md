# I1 draft: the row-one reach test for closed types, and all of them below BHO

2026-12-14, Claude subagent (Lean). Follows A-R1013 (`Gain2ClosedTypes.lean`,
`Gain2ClosedTypesHoward.lean`). Candidate A calibration (component 8).
New modules (built, 4,074 jobs; standard axioms `propext`, `Classical.choice`,
`Quot.sound`; no `sorry`, no `native_decide`):

* `lean/LogicUnity/CrossRepo/ClosedTypesHowardScale.lean`
* `lean/LogicUnity/CrossRepo/ClosedTypesHowardCarry.lean`
* `lean/LogicUnity/CrossRepo/ClosedTypesHoward.lean`

## Results (PROVED, Lean)

Throughout, `R₁` is the canonical pure row-one system (`canon (· ≤ 1) true`), or any
`R` presenting it where stated. `F_k` is A-R1013's `Fk k`.

1. **Reach test for closed types** (`closed_iff`, `closed_iff_opow`). For every `k`
   and every epsilon number `a`:

   `R₁(a, a^a·(k+1)) ↔ a ∈ range F_k`.

   `k = 0` is `self_power_iff`. This extends `TransfiniteContexts.self_power_iff` from
   reaches up to `a^a` to all reaches `a^a·n` (n finite).
2. **Exact values** (`Fk_zero_isLeast`): `F_k(0)` is the least epsilon `x` with
   `R₁(x, x^x·(k+1))`. **`sup_F_isLeast`**: `sup_k F_k(0)` is the least epsilon `x` with
   `R₁(x, x^x·ω)`. It is itself of every finite closed type (`sup_mem_range_Fk`).
3. **The hypothesis of `sup_F_le_howard_of` is proved** (`reach_mem_range_Fk`):
   an epsilon `x` with `R₁(x, ε_(x+1))` is of type `F_k` for every `k`. Hence
   `sup_F_le_howard : sup_k F_k(0) ≤ howardThreshold`, and `howardThreshold` is of
   every finite closed type (`howard_mem_range_Fk`).
4. **Strictly below** (`sup_F_lt_howard`): `sup_k F_k(0) ≤ towerMinimum 2 <
   howardThreshold`. `towerMinimum 2` (least epsilon reaching `ω^ω^(x^ω)`) is of every
   closed type (`towerMinimum_two_mem`); `towerMinimum` is strictly increasing with
   supremum `howardThreshold`.
5. `sup_F_below_both`: `sup_k F_k(0) < howardThreshold` and `sup_k F_k(0) < gain 2`.

## Mechanism

* **The self power as a scale** (`selfScale`). For epsilon `a`, `sp a = ω^(ω^(a+a)) = a^a`
  is one growth step over `a` with step `a+a`, so `rowOne_growth_endpoint` gives its
  exact cap `sp a + (a+a)` (`sp_cap`). An additive copy preserving `a → sp a + a` and
  `sp a → sp a + (a+a)` makes `f a` epsilon and `sp (f a) ≤ f (sp a)`
  (`sp_trace`, via `rowOne_growth_forces_lower_bound`): the step `a+a` moves to
  `f a + f a` with the copy, so no constant marker is needed. With a band term for
  `ks a + e` this is a `PowerScale`, and `scale_coefficient_succ_of_room` applies.
* **Self contexts** `sp b·M + sumL L b` (`ClosedTypesHowardCarry`). Their lower terms
  are protected below `b^b` (`tail_protected` + `PTail.mono`), giving a source chart
  (`selfChart`) and the depth-zero carry (`self_base_carry`). A bare `b^b` has its
  first two multiples of the source free, so that chart starts at offset 2 (the
  analogue of the coefficient-one case of `base_carry`). `selfContexts M` adds these to
  `TransfiniteContexts.contexts`; one extra field (`e ≤ φ`) keeps exponents under the
  floor when `L` is empty.
* **Induction on k** (`self_next`). `carry_all` over `selfContexts (k+1)` with base
  `F_k` (its test is the induction hypothesis) gives
  `R₁(a, a^a·(k+1) + a^(2+j)) ↔ Test j F_k a` for `j < a`. The diagonal `j → a`
  (as in `self_power`) gives `R₁(a, a^a·(k+2)) ↔ ∀ δ<a, D δ F_k a = a`, i.e.
  `ClosedOver F_k a`, i.e. `a ∈ range F_(k+1)`.

## What this means for gain 2

Chain (all Lean): `L(1) = F₀(0) < … < F_k(0) < … < sup_k F_k(0) < gain 2`, and
`sup_k F_k(0) ≤ towerMinimum 2 < howardThreshold` (= BHO by Wilken, as cited in A-R239).

* The finite closed types do **not** reach BHO. They fill only the row-one interval
  between reaching `x^x` and reaching `x^x·ω`, far below the next epsilon.
* So the A-R1013 lower bound `gain 2 > sup_k F_k(0)` is compatible with both
  `gain 2 < BHO` and `gain 2 ≥ BHO`. **Whether gain 2 ≥ BHO is still open.** These
  results do not bound it from either side. Qi's claimed `r(p_BO) = ψ(Ω_ω)` needs gain 2
  (or a later stage) above BHO, so closed types of finite level cannot supply that.
* Any route to BHO through types must pass reaches of the form `x^(x+1)`, `x^(x·2)`,
  `x^(x^2)`, …, `ω^ω^(x^ω)`. In Lean, already `towerMinimum 2` is of every finite type.

## Open / next

* CONJECTURE: the same scale method gives transfinite types. Reaching `x^(x+β)`
  (and then `x^(x·γ)`, …) should be the closure test of a type indexed by `β`. The step
  is a `PowerScale` with exponent `ω^(a+a)+…` (a growth step over `ks a`). This would
  give `F_α` for transfinite `α`, and a row-one description up to `towerMinimum 2`.
* The decisive comparison for gain 2 vs BHO is unchanged. Either deeper copy-head stems
  must be shown to dominate a row-one test reaching `ε_(x+1)`, which is a lower bound
  ≥ BHO, or an upper bound for gain 2 below BHO is needed. Neither is attempted here.
* The ψ-notation values of `F_k(0)` and `sup_k F_k(0)` are not computed here. The
  A-R1013 reading (`F_k(0) ≈ ψ(Ω^(Ω^Ω·(k+1)))`, CONJECTURE) should be rechecked against
  the exact row-one descriptions in `Fk_zero_isLeast` and `sup_F_isLeast`.
