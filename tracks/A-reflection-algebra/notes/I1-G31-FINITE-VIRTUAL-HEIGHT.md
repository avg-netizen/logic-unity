# G31: only finite virtual height is needed for each input pattern

**Later refinement:** [interleaved ceilings](I1-G31-INTERLEAVED-CEILINGS.md)
reduce the sufficient height to L+1. The original L+3 argument is
retained here for use as an independent bound.

**Set-theoretic proof on paper.** A pattern of length L is ranked if
there is a virtually (L+3)-huge* cardinal, in the terminology of
[Gitman–Schindler, Definition 2.3][GS]. Therefore virtual n-huge*
cardinals for arbitrarily large finite n suffice for general_i1;
they need not be the same cardinal. In particular an ω-iterable
cardinal suffices. This improves the earlier virtually-I3 hypothesis.
It does not give unconditional general_i1 or a lower bound on its
strength, and does not assert totality of Laver F.

## Finite budget for a seed

Let B=L+1, the largest valid name. Take a virtual elementary
j:V_α^V→V_β^V with critical sequence κ_0, ..., κ_(B+2) below α.
Each of these points is a limit of limit ordinals, as in the suffix
proof. All rank segments and finite-rank codes ending at or below
κ_(B+1) fit below κ_(B+2). This includes the higher-step pads.
Thus the bounded formulas have their ground truth both in V_α^V
and in V_β^V whenever their parameters and all their codes are below
this bound. The rank-coding argument only needs the explicitly
bounded sets and powersets, not that α and β themselves are limit
ordinals or equal.

Every required chart entry is κ_i with i≤B. A starting consecutive
row uses ordinary finite compositions on restricted rank segments,
then finitely many applications of first-order elementarity of j.
When transporting a row whose current maximal index is R, by a
suffix shift of size d, choose the source ceiling κ_(R+1) and target
ceiling κ_(R+d+1). The suffix routine never overshoots the demanded
final maximal index, so R+d≤B. To obtain that outer map, start from
the step-d consecutive fact ending at κ_(R+d+1−a), where a is the
threshold, and apply first-order elementarity a times. Even the last
transported formula is below κ_(B+2). All intermediate restrictions
of j remain inside its domain ranks; a global self-embedding is not
needed. Read the transported formula as ground virtual existence.
The same two-pad system may be restricted to the spaced ordinals
below κ_(B+2): downward images are below the source ceiling and
interpolation images are below the incoming top.

The finite chart suffices for a full certificate of the seed.
Its subsequent literal calls may grow without any width bound:
closure is on the whole well-ordered carrier, not just the B+1
named points used in the seed.

## Comparison with known large-cardinal notions

The cited paper's Theorem 4.14 says that an (n+2)-iterable cardinal
κ has V_κ satisfying the existence of virtually n-huge* cardinals.
An ω-iterable cardinal supplies each of these finite instances in
the same transitive V_κ. One may apply the finite proof inside V_κ
and use the resulting rank function as a ground well-foundedness
witness: the raw patterns and call relation are the same, so a rank
witness there certifies the ground computation tree as well.
Equivalently the bounded virtual existence tests for the supplied
rank segments are absolute back to V. Theorem 4.20 of the same source
places ω-iterability below virtual rank-into-rank in consistency
strength. These comparisons are only **upper** bounds for the raw
rank-existence assertion.

[GS]: https://victoriagitman.github.io/files/virtualLargeCardinalsEdited.pdf
