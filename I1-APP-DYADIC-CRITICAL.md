# From Laver F to Qi's numeric f in the actual dyadic tables

**[Lean]** `AppDyadicCritical.total_of_F`: if every term
`u_k = 1 · (1 · … · 1)` is nonzero in some dyadic Laver table,
then for every valid literal basic Laver pattern `P` and positive
`m`, there is exactly one `v` with `QiEvaluator.Computes P m v`.
There is no external action-model assumption. The premise is the
totality statement for F used in this repository.

The adapter uses the [Dougherty–Jech construction, §§4 and 7](https://arxiv.org/abs/math/9209202),
but works directly on Unity's one-generator terms and Lineages' literal
finite tables. The input algebra uses only application and does not
formalize the full two-sorted structure.

1. `absorb` proves the depth bound that upgrades the generator-orbit
   premise to eventual nonzero observation for every term.
2. The critical point is the largest zero level. Acting at `k`
   is the signature of application to the actual dyadic column
   `2^k`. The first-hit period divides the dyadic table size; the
   period at the next level can at most double. This checks the
   strict action law on ℕ. The same first-hit test
   proves replacement by the dyadic column of the argument's
   signature, giving the critical point of application. Actual
   dyadic LD then gives compatibility of application and the action.
3. Quotient by equality at all finite levels. The class of a term has
   the same observations as that term. At each cap, the cap itself is
   a common active level for all words of smaller critical point, by
   the exact largest-zero criterion. Apply the semantic evaluator.

Lean 4.32.0-rc1 checked 18 declarations with only `propext`,
`Classical.choice`, `Quot.sound`. The proof uses the all-level
dyadic LD, homomorphism and period lemmas from Lineages, not bounded
table experiments.

This is the **forward** direction for the **numeric** evaluator.
No converse, eventual termination of F in ZFC, rank existence for all
raw patterns, totality for structured yarns, or full Carlson/Wilken I-1
is claimed.

## Quantitative consequence

**[Lean]** `AppDyadicOutputBound.pow_output_le_F`: in the same setting,
if a valid tape with `n` rows computes output `v` at positive input
`m`, then `2^v ≤ F(m+n)`. The input supplier puts the top pin at
`κ_(m+n)`, the semantic evaluator gives a lining of length `v` on
that same cap, and `lin_nat` supplies the exponential lower bound.
`kappa_eq_F` identifies the actual orbit critical index with the
signature of the corresponding Laver term. The first successor
trace `1 → 2 → 8` gives the local check `256 ≤ F(4)`; this is not a
new record bound for F(4).

`fuelKey_lt` gives a separate explicit integer descent:
`2^(cap+1) − value_at_cap(last_word)`. A cap drop remains strict even
if the table value starts over; at a fixed cap the table value rises.
The next theorem threads this integer measure through the implementation. All five printed declarations were
checked with Lean 4.32.0-rc1 and standard axioms only.

## A single-value stack budget for the implementation

**[Lean]** `AppDyadicFuel.uniform_fuel_of_F`: assuming total F, for
a valid tape with `n` rows and input `m>0`, every fuel at least
`2^(F(m+n)+1)` produces the same numeric result. This is stack fuel,
not a running-time or memory bound. A successor clause still performs
`2^m` calls at varying inputs, but every one uses the same decremented
stack budget. The generic `successor_trace` now permits each chunk to
return an actual fuel-bounded evaluator result as well as linedness.

The formal budget uses one entry of F. Proving it from just that one
entry being defined, instead of the global total-F hypothesis that
constructs the canonical action, remains open here.

Rechecked the five bridge modules in dependency order with Lean
4.32.0-rc1: 39 axiom prints, all standard, no warnings or errors.
