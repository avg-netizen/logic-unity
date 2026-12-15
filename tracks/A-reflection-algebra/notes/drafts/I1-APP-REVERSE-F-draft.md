# Draft: the converse from Qi's numeric f to Laver's F — reduction and obstructions

2026-12-15 · Claude subagent (Lean), Component 12 / Candidate A. Lean:
`lean/LogicUnity/CrossRepo/AppReverseF.lean`, `AppReverseFBO.lean`. Built with
`lake build` (3,898 jobs). Every printed declaration uses only `propext`,
`Classical.choice` and `Quot.sound`, or a subset of them. There is no `sorry` and
no `native_decide`. The only `decide` calls are the concrete validity and stability
checks of the fixed tapes p_BO and Floor.F.

## Outcome in one paragraph

No converse is proved. What follows is the exact reduction to one blocking lemma, and
three proved obstructions that locate where any converse would have to live. (1) The
converse inequality F(r) < g(f(P_r, r+c+1)) is a *supplier* statement. If the supplier
holds on tapes that already have raw ranks, then **F is total outright, with no Qi
hypothesis**. That is Dougherty–Jech's open problem (unprovable in PRA by DJ 9.1, known
only from the existence of n-huge cardinals for every n). (2) No *fixed* valid stable tape
works with any primitive recursive g. More generally, no family that one stable tape
numerically dominates works under total F. (3) Inside the BO floor hierarchy, a
converse family must reach stage index at least about 2^(r−7) infinitely often. That is
the stage p_BO itself selects at input r−7.

## 1. Statement of the target and its exact reduction  [PROVED]

`Supplier P c g` holds when every tape `P r` is valid and every output v with
`Computes (P r) (r+c+1) v` gives a level n ≤ g(v) with [u_r]_n ≠ 0. This form does not
presuppose that F(r) exists.

* `ftotal_of_qiTotal`: a supplier together with Qi totality gives Laver F total (`∀k ∃n
  evalL n (uL k) ≠ 2^n`).
* `F_lt_of_supplier`, `supplier_iff_lt`: under total F, a supplier is **exactly** the
  pointwise inequality `F(r) < g(f(P_r, r+c+1))` (with F = `sig H (uL r)`), with no slack.
* `ftotal_of_ranked_supplier`: if every `P r` has a raw rank, the supplier alone proves F
  total. Every family this repository can currently evaluate (Floor.bare n, compact k,
  p_BO, gain limits, forest patterns) is in that case. So "prove the converse on a
  ranked family" is literally "prove Laver's F total". By DJ Theorem 9.1 (cited, not
  formalized) that cannot be done in PRA. It is open in ZFC (DJ §10, "main open
  problem"; Qi v5 intro: "no axiom system weaker than ZFC+I3" is known to prove it, and
  DJ §9 records the n-huge level-by-level bound).

**Exact blocking lemma.** Give an explicit family P_r, c and g with `Supplier P c g`.
Any useful version (one that does not prove F total outright) must use tapes that have
no known rank. The Qi-totality hypothesis is then what makes them evaluate.

## 2. Successor extensions and the tower  [PROVED]

`succExt P = P ++ [(0,1,2,n+1,n+2)/2]` (n = |P|). It is valid whenever P is valid
(`succExt_valid`), it is of successor type (`succExt_case`, via `case_node`), and its
`dropLast` is P. Hence `f(succExt P, x) = f(P,·)^[2^x](x)` (`succExt_computes`). Iterating
gives the tower `tower f k`. If f is monotone and strictly expansive, then
`ack m y < tower f m (y+1)` (`ack_lt_tower`), and one level higher absorbs any input
shift: `ack M (f(x+d)) < tower f (M+1) x` once `2^x ≥ d+3` (`ack_after_shift_lt`).

## 3. Fixed-tape obstruction  [PROVED]

* `ack_lt_F_eventually` (under total F): for a valid stable Q, shift c and level M, and
  every r ≥ |Q|+M+1+(|Q|+M+c+5), `ack M (f(Q, r+c+1)) < F(r)`. Proof: apply the forward
  bound `2^f ≤ F(m+|P|)` to `succExt^(M+1) Q` at input r−|Q|−M−1.
* `primrec_lt_F_eventually`: the same for any `Nat.Primrec g`, using Mathlib's
  `exists_lt_ack_of_nat_primrec`.
* `no_dominated_supplier` (under total F): no supplier with primitive recursive g
  exists when one stable tape dominates the family numerically at the relevant inputs.
* `no_constant_supplier` (**unconditional**): if a stable tape has total f, it is not a
  constant supplier for any c and any primitive recursive g. The supplier would make F
  total, and then the obstruction applies. `constant_supplier_refutes_qiTotal`: a
  constant supplier on any valid stable tape refutes Qi totality.
* Instances: `no_constant_bo_supplier` (p_BO; `bo_stable` by `stable_of_local (by
  decide)`), `no_constant_floor_supplier` (the five-row Floor.F).

## 4. Rate inside the BO floor hierarchy  [PROVED]

* `tower_σ_le`: the successor tower over Floor.bare n stays below Floor.bare(n+k). This
  uses the literal `iterate_previous_le` and stage monotonicity through
  `prefix_input_down`.
* `ack_bare_lt_F` (under total F): if `n+M+1 ≤ 2^x+1` and `c+11 ≤ 2^x`, then
  `ack M (f(bare n, x+c+8)) < F(x+7)`. The witness is p_BO at input x, which evaluates
  bare(2^x+1).
* `no_slow_bo_supplier` (**unconditional**): if, for every K, eventually
  `h(r)+K ≤ 2^(r−7)`, then `r ↦ Floor.bare(h r)` is not a supplier for any shift and
  any primitive recursive g. Examples: bounded h, h(r)=r, h(r) ≤ 2^(r−8).

## Reading

The numeric evaluator `Computes` makes no reference to the tables. Its clauses are
`m·2^m`, iteration `2^m` times, `E` and `M`, so a converse cannot "read off" a period
from an evaluation. The only possible mechanism is the one in §1. Qi totality on tapes
with no known rank must yield a table level. On ranked tapes this mechanism is
equivalent to proving F total. On fixed tapes, and on slow families inside BO, it is
refuted. [CONJECTURE, not checked] The same refutation extends to any family
numerically below p_BO's own stage at input r−O(1). That would need a stage-domination
lemma for compact/gain-limit families, which is not done here.

Not claimed: any converse, any upper bound on F, any statement about F(4), rank
existence, or full Carlson/Wilken I-1.

## Possible next steps

* Test the exact blocking lemma against the smallest tapes **without** known rank
  (p_init's descendants; Qi's Future Work question on copyability). Look for a mechanism by which
  their evaluation could force a nonzero level. The fixed-tape theorem shows that such a
  family must also climb.
* Dot's handoff might instead mean the reverse comparison *inside* the Qi hierarchy:
  f(p_BO, m) ≤ G(f(gainLimit, m+c)). That is a separate, tractable target. The
  Floor.F sandwich `f(Floor.F,m) < f(p_BO,m) < f(Floor.F,m+1)` is the known analogue.
