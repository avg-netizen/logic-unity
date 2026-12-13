# General I-1: December 13 continuation checkpoint

## Literal rank results

- **Native starters are closed.** `all_start_tapes_ranked` covers every finite
  pair count, using rooted receiver stacks and one growth rule for each
  remaining relay. `RawI1NativeCoverage.native_closure_ranked` covers their
  actual calls and base-containing prefixes. This settles the three-pair
  testbed as well as larger starters.
- **There are ranked tapes beyond that entire closure.** The original
  `outside805` has rank ω². The arbitrary-width theorem supplies a stable
  tape of that exact rank with a row of width 2q+2 and step q for every
  q≥3, outside every native starter closure. The mixed-width theorem uses
  a single recursion for any finite word of such widths. Its two moves
  replay the whole preceding word, in order.
- **These returns can carry an arbitrary isolated ordinal payload.**
  `RawPayloadOverlap` gives β+γ·2^|W| for the finite run and β+γ·ω for
  its boundary over a prefix of rank β. A-R955's erasure theorem covers
  the whole call and completion schedule, including failure, on the
  mixed-header isolated grammar. These results require the specified
  buffer or seam, and do not classify unrestricted double overlaps.

## BO rank and what is still numerical

Write ν for the rank of the fixed eight-row `BOGainLimit.gainLimit`
and g_n for the compact gains. Lean now gives:

- `HasRankRaw Named.bo ν`. The ω-product alternative is eliminated.
- The n+1-st bare stage has rank exactly g_n, including the two early
  stages. Earlier contributions are absorbed in ordinal addition.
- At every positive expansion index m, the original and compact BO
  limits have the same child rank g_(2^m), not just the same supremum.
- Literal 5/4/3-pointer reactivation gives
  g_(n+1)·(ω^ω)^ω ≤ g_(n+2). Repeated bridges make real M calls;
  their completion schedule preserves the needed pointer prefix.
- The reusable reactivation theorem bounds iterations of a witnessed
  monotone transfer and the next fixed point of a witnessed normal
  transfer. A collapsing-notation transfer is not yet instantiated.

For **ν=ψ(Ω_ω)** the precise outstanding comparison is an upper bound
on all g_(2^m) by ψ(Ω_ω), and strict cofinality of those same gains
below it. There is no remaining choice between two series branches.
The uniform signed order-one supplier is executable below its stated
horizon, with coverage and cap semantics stated as source laws in
Lean; it is not a literal Qi compiler. A numerical proof of L(1)<ν
would immediately give an actual literal L(1) descendant, by
`BOCalibrationEndpoint.literal_below_compact_limit`. The comparison,
the L(1) witness, and the broader Carlson identification remain open.

## Next general-I-1 proof target

The open coverage gap is arbitrary valid tapes, including Clean
archive-only reactivation. None of the new closed grammars proves
that an arbitrary Fresh receiver has a Block, or that all archive
reactivations terminate. A next proof must construct a global
reflection/self-sampling mechanism that covers donors outside
the rooted and isolated grammars, rather than adding another
conditional local exit guard. Alternatively, compare the exact
BO fundamental family to the uniform collapsing system. No new
p_init or incremental Veblen sub-band work was used for these results.

## Checks

From the `lean` project, build the imported modules, then run
`lake env lean verification/i1/Dec13GeneralI1CloseoutAudit.lean`.
It checks the named endpoints and verifies the selected modules'
axiom closures. This is not an audit of the entire repository.
