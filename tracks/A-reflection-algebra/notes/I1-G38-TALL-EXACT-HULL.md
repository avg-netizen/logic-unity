# A single tall exact hull gives the canonical infinite clique

Three Lean modules isolate a sufficient source for the genuine
common-roof conclusion. Let A be a suborder closed for both signs of
the canonical ternary recursion and for cap-inclusive finite
positive-diagram sampling. Suppose its intersection with the points
below b is a proper initial segment and b lies in A. If the
ordinal collapse of A **reaches b again**, then it gives a canonical
infinite T clique below b.

The original b collapses to a<b, and the unique original c∈A at
collapse position b satisfies c>b. For any finite test through c,
sample it in A while preserving both b and c, the protected lower
points, and all tested T facts; then collapse. This sends b to a and
c to b. Including c both keeps the image of all earlier points
strictly below b and lets the same pullback preserve the first
triangle even at its roof. That is the marked ladder extension,
so it constructs all three-point edges on a single infinite chart.
A full first-order elementary cap map is not needed.

`clique_of_cardinal_hull` makes the height test concrete. If b is
an infinite initial ordinal, a hull of cardinality |b| that contains
a maximum has order type strictly greater than b: equality would
give a maximum to a limit ordinal. If the hull's part below b is
smaller than |b| and downward closed, this supplies the required
gap at its named boundary.

## An ordinary Chang sufficient assumption (paper reduction)

Use the canonical ternary relation on [0,ω₂], with the distinguished
predicate [0,ω₁) and names for 0, ω₁, and ω₂. Add the countable
finitary witness operations from `countable_ternary_operations`;
enumerating the finitely many outputs of each operation makes this
a countable first-order expansion. Add countably many unary
functions enumerating the strict predecessors of every ordinal
below ω₁. Every such ordinal is countable.

The ordinary elementary-substructure instance
(ℵ₂,ℵ₁) → (ℵ₁,ℵ₀) supplies a substructure A closed under these
operations. It has cardinality ℵ₁, contains the named maximum, and
its countable part below ω₁ is downward closed by the enumerators.
The Lean cardinal criterion and pullback therefore apply. For the
standard elementary-substructure formulation see
[Foreman, Chang's conjecture, p. 2](https://www2.kobe-u.ac.jp/~hsakai/RIMS2010/slides/Foreman.pdf#page=2).

This is an upper bound on a **sufficient** hypothesis, not a
consistency lower bound or a theorem that an arbitrary tall hull must
exist in ZFC. Ordinary two-cardinal transfer to some elementarily
equivalent model would not give the required well-founded suborder
of the actual canonical diagram. The small fixed-tail construction
provides the opposite height inequality and does not by itself yield
a tall hull. The proof concerns canonical ternary T, not a suitable
high row of the full two-phase ordinal diagram. Neither result
settles unconditional general I-1.
