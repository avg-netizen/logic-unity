# First failing roofs in the canonical ternary recursion

25 December 2026. Row 36, components 4 and 8. See
`tracks/A-reflection-algebra/notes/A-R1417.md` §§2 and 5.
All references below are Lean declarations in
`LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof`,
in `lean/LogicUnity/CrossRepo/CodexFirstRoof*.lean`.

## Scope

A finite interval above the boundary can be moved as a whole when a
specified family of unary predicates on the old segment is sampled.
For a boundary with cofinally many incoming triples at its third
successor, no old pair reaching the boundary can fail at or before
its fifth successor. There are also results for widely separated points.

The general question about **three arbitrary** new points remains open.
A bound on the number of points says nothing by itself about the length
of the interval they span. There is no general bound here on the
function D of A-R1416, no proof of the infinite clique, and no conclusion
about ranks of all valid tapes.

## Statements

Write b for the boundary and z for a possible first failure.
`Clear n b` says pairs with both ends below n reaching n reach b.
`Lasts b z` requires every old pair reaching b to persist to every roof
strictly before z and above its middle. Write `Mark a b` for T(a,b,b+1).
`Copies b F` fixes **every** entry of F below b and moves the rest
below b, preserving order and every positive T atom on F.

* `clear_of_triple` proves T(a,u,v) implies Clear a v. First reflect
  below u. Then use the same triple to move that response below a.
  In particular every mark at b gives a clear cut below b.
* `copy_two` and `first_failure` prove the two-point argument in
  A-R1417. They use only clear cuts cofinally below b (`Often`).
  A first failing roof is a successor and has an obstruction containing
  its predecessor and at least three new entries.
* `Samples.frequent` derives cofinal clear marks from the existing
  initial-cut sampler on the **old** segment, with no extra unary
  predicate. `copy_boundary` takes b, b+1, and any larger point below z.
  `past_three` excludes first failure through b+3 under this sampling.
* `Incoming.two_more` has no first-failure hypothesis. For b < r ≤ b+3,
  if for every finite set strictly below b some n above that set has
  T(n,b,r), then Clear b (r+2). In particular `past_five` excludes all
  failure through b+5 for r = b+3. The assumption at r = b+3 is
  stronger than cofinal first marks. The proof uses `compose_two`, a
  composition at second successors. Only the last response is lowered.
* `copy_wide_terminal` handles any number of upper entries ending in
  v < w if there is T(k,v,v+2) with k ≤ b above the old entries.
  `copy_clear_terminal` needs just the first mark at v from such a
  clear k when all incoming sources in the test at v are old.
  `terminal_bounded` then forces a bound on all old sources at v in
  an obstruction. For b < v that bound is equivalent to the absence
  of Mark b v under the stated `Frequent` and persistence hypotheses
  (`all_iff`).

## Arbitrary finite intervals

Let the largest position allowed in the test be w = r+1, r ≥ b.
Require the interval from b to r to be finite, b a limit, and Lasts b r.
For cofinally many n < b, require the following on **old points only**.
Every finite old diagram maps below n fixing its points below n, while
keeping order, T, pairs reaching b and the unary predicates

    x ↦ T(x,y,t)     for b ≤ y < t < r.

These are `Colors n b r` and `ManyColors b r`. For w = b+3 the only
extra predicate is Mark x b. For w = b+4 there are three, of which the
one at b+1 can only use the least old mark or an earlier source
(`First.blocks`). No new assumption is made about negative atoms in
the sampled set. `copy_interval` copies any finite F at or below w.
`further` gives Clear b (r+2).

The reason is that a positive atom at the last point only needs signed
agreement **strictly earlier**. The order used for the collapse retains
all points below n and all points from b on. By `Colors.sample` one can
sample below every retained middle before w. For an earlier false
triple with source below n one can even sample a failure. A response
there would pull back, since all protected parameters are already kept.
For the other false triples strictly before w, all three points are in
the finite interval. Choose one failing test for each and keep its old
points below n (`earlier_finite`). The proof of `Compression.at_last`
now gives agreement on earlier triples and positive transfer at w.
`interval_shift` closes the gap and shows that the whole interval fits.
The compression lemma also applies to other suborders if the stated
earlier failures are retained.

## Three separated positions

For b ≤ u < v < w < z, `copy_all_marks` works if every old mark at b
gives T(x,u,v). `copy_first_empty` works when no protected old point
requires one. `three_obstruction` puts the remaining requirements
together. There must be a protected source for T(x,u,v) and a missing
old mark at that pair of positions. When v = u+1 one must have b < u,
the sources at both u and v are bounded in the old part, and **every**
incoming source at v is the first old mark at b. When v > u+1, every
old source for T(x,u,v) must be a limit of marks at b. For a new
approach to the outstanding case, the missing mark need not itself be a
protected point. A proof lifting tests has to account for it anyway.

## Checks

All thirteen modules were checked with Lean in the project environment.
`Check.lean` and `Check.log` record the joint axiom audit of 155
declarations, including 115 theorems. The allowed set is propext,
Classical.choice and Quot.sound.
