# G37 referee verdict: pass with fixes, still a conditional paper theorem

I did not find a gap in the finite-iterate or flat-rank route to the
conditional G31 result after making the two local verification steps
explicit. The fixes below separate what is visible in a short rank
segment from what is reconstructed in a powerset-free transitive
model. This is a referee pass, not independent peer review, a Lean
formalization of large-cardinal arguments, or a proof in ZFC alone.

## 1. Signed game certificates in weak models: pass

In [Powerset-free supplier §1](I1-G31-POWERSET-FREE-SUPPLIER.md#1-the-two-sided-finite-map-test-is-available-in-zfc-minus),
Collection is over the **set of legal answers to a fixed request**.
It collects a set of traps, not the class of all possible traps.
They may overlap. Pointwise least labels work because a state can use
the request belonging to a certificate that realizes its least label;
for a root label taken from the added artificial trap, use the original
request instead. Each reply then has a strictly smaller *least* label.
After Separation of all positions with some losing certificate, none
of the complementary positions can have a request with no reply in
the complement. This is `ordinalTrap_merge` and
`support_of_no_ordinalTrap`.

The two signs are already incompatible by a **single least-label
argument**, without invoking an infinite external choice sequence.
From a position both supported and marked, take a common such
position of least trap label. It is legal by support. Its trap request
has a supported, hence legal, reply, which is marked at a smaller
label. This also explains why the compatibility check survives passing
between transitive models with the same finite arena.

The weakly amenable shift needs the bounded oracle trace, not full
Łoś in an external predicate. That step and its formal logical
fragment are in [the bounded-shift referee note](I1-G31-REFEREE-BOUNDED-SHIFT.md).
Read ordinary finite iterability and its hereditary-size convention
as in [Gitman–Schindler §4][GS], and use Collection in the ordinary
membership reduct as in [Gitman–Hamkins–Johnstone][GHJ].

## 2. The rank anchors and exact margins: fix the witness format

In [Master proof §1](I1-G31-MASTER-PROOF.md#1-ground-virtual-tests-and-exact-margins),
avoid claiming that a bounded universal quantifier over separately
quantified existential witnesses is automatically in the right normal
form in a short rank segment. Use **one set graph for the entire named
anchor** instead.

For ordinal d, a certificate consists of a transitive set B and a
set G of Kuratowski labelled pairs. The checked bounded statements
are: every x in B has some label a in the von Neumann ordinal d; every
member y of x has any of its allowed labels strictly below a; each
r in a is at most some allowed label of a member y of x. The two
last clauses give equality of a with the supremum of the successor
ranks, not just an upper bound. By ordinary well-founded induction,
any such label is the actual rank. Uniqueness need not be assumed.
Because the label constraints and pair membership are all checked
with quantifiers bounded by the supplied sets and the ordinal
parameter, existence of its graph is genuinely Sigma-1 in the
membership language.

For the real anchor B = V_d, use the set graph of the true rank
on V_d. Its rank is at most d+3; at a limit d it is at most d.
Thus in any full V_alpha with d+4 <= alpha, both the set and this
complete witness exist. Use two separate formulas:

1. There is one correct graph for the named transitive set B.
2. There exist a point outside B and a transitive domain/graph
   certifying that point's rank below d.

The first holds and the second fails for the real V_d. Bounded
verification in any transitive rank segment is sound. If the proposed
name omitted an actual low-rank point, the complete graph for the
real V_d (not a separately iterated family of witnesses) would witness
the second formula. Sigma-1 elementarity in **both** directions,
with the same margin on the image side, therefore pins down the image
of the named rank set exactly. Relativizing any fixed formula to
these named sets makes its membership quantifiers bounded.

`ReflectionRankAnchor.lean` checks the exact certificate, its
completeness, and both explicit graph rank bounds in `ZFSet`.
This does not formalize the syntactic interpretation of ZFC-minus
or the assertion that a particular membership embedding is
Sigma-1-elementary.

## 3. Last source cut and row transport: pass with the masks explicit

[Flat rank cuts §§1–2](I1-G31-FLAT-RANK-CUTS.md) is a separate
full-elementarity route, not an application of the preceding Sigma-1
test at height q+1. `ReflectionFlatCodeRanks.lean` verifies that
each tagged point and each finite graph lies below the limit q,
and that a flat table of such codes has rank at most q. As a
control, a right-nested Kuratowski code with endpoint rank r
has rank r+2n after n pair layers. Thus the flat encoding, not just
the finite arity of each individual game position, is essential.
Every candidate satisfaction table and support is tested separately.
We do not need a rank bound on a table **of all** tables, or on
rejecting labels.

For the older two-pad membership proof check the exact row lengths
against `ReflectionCompletion.ImageAt` and `ImageSys`:

* For a step-three six-entry row the source cap is its third point.
  Its step-one triple has that point as **top**, not as an
  interior point. Hence the full low-padded truth test really
  must fit in the high pad. One pad is not asserted to suffice.
* For a suitable row of length 2l+1 its source cap is entry l
  in zero-based indexing. The requested u's are strictly
  below that cap. Their images lie above every old right pin
  except the top. Clipping at the last requested u supplies the
  balanced row of length 2(l+k) at stage k; retaining the whole
  map supplies the final row of length 2(l+k)+1. The chain-local
  interface needs only one insertion at a time with the indicated
  prefix; it is not invoking full image on an arbitrary tape.
* In the two-stride adapter, source indices through 2L+1 are
  strictly below its cap. Ordering alone extends through 2L+3;
  the last image pair is target-only. The extra odd index in an
  inner shift makes the entire old higher-step fact visible.
  An unspared cap would only show its step-one facts. The suffix
  induction in `ReflectionFiniteSuffix` preserves the already
  placed prefix and never overshoots the final chart.
* [Qi v5][Qi] §§2.6, 2.10–2.12, 2.20–2.24 and 4.10 distinguish
  copyability before the successor/limit clauses. The implementation
  follows this order and completes **all** suitable rows of the
  copied tape in descending index order. Numeric successor iterates
  the same deleted tape at changing positive numbers, not at one
  frozen input. For limits m>0 the rank proof's child indexed
  m-1 is the requested E(m). This is exactly the code and
  eventual-fuel interface in `QiEvaluatorTotality`.
  The conclusions concern rank existence and numeric f, not Qi's
  linedness theorem, Laver F, or ordinal calibration.

## Reproduction and scope

The accompanying audit checks the set codes and local rank
certificate with standard Lean axioms. Together with the bounded
oracle and game replay, this closes the concrete proof obligations
identified during the reread. The paper steps about transitive
models, the actual shifted ultrapowers, coding of satisfaction,
and invariance under the forcing collapse remain visibly outside
the kernel checks. No new consistency lower bound is claimed for
general I-1.

[GS]: https://victoriagitman.github.io/files/virtualLargeCardinalsEdited.pdf#page=7
[GHJ]: https://arxiv.org/abs/1110.2430
[Qi]: https://arxiv.org/html/2501.06733v5
