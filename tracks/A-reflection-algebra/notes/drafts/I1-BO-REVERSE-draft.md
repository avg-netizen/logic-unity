# I1-BO-REVERSE (draft): the reverse comparison inside Qi's hierarchy

2026-12-15 · Claude subagent (Lean). Complements Dot's lower bounds in
`I1-BO-NUMERIC-GROWTH.md` (BOQiGrowth, BOQiGrowthHierarchy, BOQiFloorEnvelope).
This is the internal target A-R1066 proposed in place of the converse to Laver F.
Lean: `lean/LogicUnity/CrossRepo/BOQiReverseTransfer.lean`, `BOQiReverse.lean`.
Both are built with `lake build`. They use only the standard axioms, with no
`sorry` and no `native_decide`. `decide` appears only on five concrete closed
facts about bare(1) and the seed.

## Result

Write ρ_n(x) = f(Floor.bare n, x) and z_n(x) = f(compact n, x). Let k = 2^m and
m > 0.

**PROVED (`bo_lt_gainLimit_succ`).** f(p_BO, m) < f(gainLimit, m+1). The
constants are c = 1 and G = id.

**PROVED (`bo_pinned`, m ≥ 2).**

    gainTwo^[2^m−1](f(gainLimit,m)) ≤ f(p_BO,m) < f(gainLimit,m+1).

**PROVED (`interleave_limits`).** All of these values exist by the existing ranks.

    f(Floor.F,m) ≤ f(gainLimit,m) < f(p_BO,m) < f(Floor.F,m+1) ≤ f(gainLimit,m+1).

The three rank-equal limits interleave with input shift exactly one. The
f(Floor.F, m) ≤ f(gainLimit, m) step is new. The two middle strict steps are
Dot's results.

**PROVED (`no_bounded_gainTwo_iterate`): no bounded G at the same input.** Fix c.
Whenever m ≥ 2 and 2^m > c+1, gainTwo^[c](f(gainLimit, m)) < f(p_BO, m). So the
iteration count cannot be bounded at shift 0. At shift 1, zero iterations
suffice. The answer to "how many iterations" is therefore:

* at the same input, 2^m−1 gain-two iterations are guaranteed, and no fixed
  number suffices as an upper bound;
* one extra input absorbs every one of them.

In this sense the lower and upper bounds match up to a shift of one.

**PROVED: stage-wise version (`bare_le_compact`, `interleave`,
`bo_between_compact_stages`).** For every n ≥ 1 and x > 0, ρ_n(x) ≤ z_n(x). The
stage families interleave at every input:

    ρ_(n+1) ≤ z_(n+1) < ρ_(n+2) ≤ z_(n+2).

At the p_BO stage this gives amplify(z_k(m)) ≤ f(p_BO, m) ≤ z_(k+1)(m). So p_BO
sits between consecutive compact stages at the same input.

## Proof

1. **Domination along calls (general law, `Dom`).** A prefix of a valid stable
   tape is dominated at every input, by `prefix_input_down`. An M move is exact.
   The new step is the *first limit child*: E(P,1) is a literal prefix of
   E(P,m), via `Eiter_prefix`. Hence f(E(P,1), m) ≤ f(P, m) for every m > 0
   (`dom_E1`). This is a Bachmann-type law for Qi's evaluator. It needs no rank
   information.
2. **Monotonicity in the frozen base (general law, `transfer`).** Let D be an
   isolated suffix with base++D accessible. If f(U,x) ≤ f(U′,x) for all inputs
   from a threshold, and U′ is total, then f(inflate U D, m) ≤ f(inflate U′ D, m).
   The proof inducts on the accessibility of base++D. It synchronizes the two
   inflations through `raw_step_at_cut`, which applies to the same base++D step,
   so the two Z's coincide. In the successor case, totality of the larger side
   comes from `amplify` with W = id. Only the larger side needs stability, and
   stability propagates along `raw_stable`. This is the two-sided companion of
   `amplify_at`.
3. **The ribbon child is the inflation (`ribbon_child_is_inflation`).** Take
   part(n,3) = compact(n) ++ [nodeRow 3 (|compact n|+1)]. Then E(part(n,3), 1) is
   literally inflate(compact n, transplanted(bare n)). Moreover compact(n+1)
   dominates it at every input (`compact_dom`). The chain is the one
   `BOGainMultiplication` used for gain(n)·ω ≤ gain(n+1): prefix, M, E₁, prefix,
   M, prefix, E₁, prefix, E₁. It is reproved numerically here, because the
   ordinal lemmas there are private.
4. **The bare stage is the same inflation of bare(n) (`bare_home_iff`).** This
   is exact for every n. For n ≥ 1 it takes two M moves (Dot's seat/home). For
   n = 0, `decide` shows bare(1) → M → M → seed = compact(0).
5. **Induction on n.** For the base case, ρ_1 = z_0 ≤ z_1 because the seed is a
   prefix of compact(1). For the step, step 4 gives ρ_(n+1) =
   f(inflate(bare n, D_n)). By step 2 and the inductive hypothesis this is at
   most f(inflate(compact n, D_n)), and by step 3 that is at most z_(n+1).
6. **The limits.** f(p_BO, m) = ρ_(k+1)(m) (Dot's `bo_is_bare`). This is at most
   z_(k+1)(m), which is strictly less than z_(2k)(m+1) = f(gainLimit, m+1), by
   prefix and input monotonicity. Also f(Floor.F, m) = ρ_k(m) ≤ z_k(m) =
   f(gainLimit, m).

## Reading

At equal ordinal rank the bare and compact families differ by at most one
stage at a fixed input. The upper half, ρ_n ≤ z_n, uses the ω-pointer chain
behind gain·ω ≤ next gain. Its first expansion is a frozen-base copy of the
bare recursion. The lower half, z_n < ρ_(n+1), uses the extra frozen prefix.

So "same rank, different numbers" is exactly a one-stage, or one-input, offset.
It is not an unbounded discrepancy in shifted terms. This is consistent with the
ordinal absorption gain(n−1) + gain(n) = gain(n).

## Open

* **CONJECTURE.** A pure iteration-form upper bound at the same input,
  f(p_BO, m) ≤ gainTwo^[N(m)](f(gainLimit, m)) with an explicit N(m). This is
  not attempted. The proved form expresses the upper bound by an input shift
  instead.
* The result still says nothing about Laver F (see A-R1066) or about unrestricted
  rank existence.
