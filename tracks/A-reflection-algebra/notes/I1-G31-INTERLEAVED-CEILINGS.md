# G31: interleaving ceilings saves two points of virtual height

**Set-theoretic refinement on paper.** In the two-pad virtual proof,
a valid pattern of length L needs a virtually (L+1)-huge* cardinal,
rather than the (L+3) bound in the earlier note. As before this is
a sufficient hypothesis, not a lower bound or a ZFC result.
Use the terminology of [Gitman–Schindler, Definition 2.3](https://victoriagitman.github.io/files/virtualLargeCardinalsEdited.pdf#page=4).
The prior bounded Lean suffix theorem supplies the combinatorial
part. The present changes are to the finite rank budget.

## One-way use of the final rank segment

Write B=L+1 and let a virtual ground-rank map
j:V_α→V_β have critical sequence κ₀,…,κ_B below α.
The further ordinal κ_(B+1)=j(κ_B) lies below β; we do not
require it to lie below α. The critical points are nonzero limits
of limits and additively indecomposable, with ω² below the first.
For the latter property at the critical point, a decomposition
κ₀=u+v with both arguments smaller would present κ₀ by ordinal
addition of two fixed ordinals; elementarity would fix κ₀.
The ordinal arithmetic witnesses involved here fit below κ₁,
which is already in the source. The same property propagates
to the later orbit points by elementarity. Consecutive points
therefore leave room for the additional ordinal
δ_i=κ_i+ω², with δ_i+ω<κ_(i+1). The δ_i are themselves
limits of limits and lie in the spaced carrier. Ordinary j
sends δ_i to δ_(i+1) for i<B, where the required ordinal
arithmetic is below κ_(i+1) in the source or below its image
in the target.

A fact ending at either κ_i or δ_i fits, with both of its
possible pads and Boolean codes, below κ_(i+1). For i<B
this is sufficient room in the source. For i=B it is
sufficient room in the target. Thus a bounded fact formula is
transportable at all intermediate stages and is readable
in the target on its **last** step, even if its last
parameters would be too close to the top of the source.
Never apply j to that last formula again.

Consecutive-row facts of the seed chart use ordinary finite
compositions j^l on suitably restricted domains followed
by first-order translations. If the final point is κ_B,
the last elementarity output only needs target room. If
there is no first-order translation, the last map in the
finite composition already lands in the target rank segment,
and no evaluation at the top of the source is needed.

## Interleave a cap after each critical point

Suppose the row to transport has current maximum index R
and must shift its suffix at a≤R upward by d>0, where R+d≤B.
Use the ordered interleaving

    κ₀, δ₀, κ₁, δ₁, …, κ_N, δ_N     (N = R+d−a).

The ordinary composition j^d advances this interleaving by
**2d entries**, not d entries. Restrict it to obtain the
two-pad fact of step 2d, with source cap δ_(N−d) and target
cap δ_N. The last rank segment in this composition is allowed
to be in the target only; every previous rank segment is
below the next critical point in the source. Translate the
bounded formula a times using the one-way rule above. This
is now a fact whose critical point and caps are

    κ_a,     δ_R,     δ_(R+d).

Its pins move every κ_i for a≤i≤R by d and it fixes all
smaller chart points. Its source cap is above κ_R without
using κ_(R+1) as an additional chart entry. The last target
cap δ_B, when used, is below the target-only κ_(B+1).
An inner row with maximum κ_R still has all of its codes
below δ_R, and its image has all codes below δ_(R+d).
Ordinary preservation of the bounded formula therefore
gives exactly the required suffix transport.

The finite seed chart still only uses κ₀,…,κ_B, and the
carrier for the closure/rank argument can use the spaced
ordinals below the target-only ordinal κ_(B+1). This is a
ground ordinal, regardless of whether its finite critical
sequence is present as a sequence in the ground. Range rows
and subsequent suffix transports are in the same ground
two-pad fact system. Therefore the old certified rank
argument applies without a restriction on later call lengths.
The ω-iterable consequence is unchanged; the improvement
is the exact finite height required per seed.
