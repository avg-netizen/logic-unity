# G31: a finite virtual-height bound for all raw ranks and Qi's evaluator

**Later refinement.** [Flat rank cuts](I1-G31-FLAT-RANK-CUTS.md)
lower the sufficient per-input height from L+1 to L, using the
canonical ordinal diagram rather than the two-pad membership fact
system below. The previous proof is retained as an independent route.

**Theorem.** Fix a valid basic Laver pattern P of length L. If a
virtually (L+1)-huge* cardinal exists, P has a raw ordinal rank
and Qi's numeric f(P,m) terminates for each m>0. Hence ZFC plus
the existence of virtually n-huge* cardinals for all finite n
proves general I-1 and totality of Qi's f. A single ω-iterable
cardinal is sufficient but is not the hypothesis of the theorem.
This is an upper bound, not a consistency lower bound for I-1.

The set-theoretic argument below is on paper. The repository's
Lean proof checks the combinatorial rank and numeric-evaluator
parts, not the forcing theory or the membership embeddings.

## 1. Ground virtual tests and exact margins

Work in a ground universe V. A virtual elementary map between
two named structures in V exists in some set-forcing extension;
its domain and codomain remain the **ground** sets. A map can be
required to fix an entire specified initial cut of ordinals and to
meet finitely many other pins. The pins are ground requirements.

Here is a uniform test with finite rank overhead. With source A and
target B, a finite position is a finite list of (source, image) pairs,
legal if it is partial elementary and meets all pins on its domain.
Legality uses the ordinary satisfaction tables of the two ground
structures. A live support is a set of legal positions containing the
empty position such that for every position and each source request
there is a legal answer in the support. Collapse the domain to be
countable; a support then gives a total map by taking the requests
along an enumeration. Conversely, remove illegal positions, then at
each stage remove a position if some source request has no answer
remaining; intersect at limits. This process stabilizes by Hartogs
for the set of positions. A losing position has its least-stage
ordinal rank; the challenger can decrease that rank at every legal
response. That ordinal obstruction persists in every forcing
extension. Thus if a virtual map exists the empty position belongs
to the surviving support in V. This avoids assuming that an arbitrary
unbounded tree of finite assignments covers the domain.

If A=V_e and B=V_c, e≤c and c>ω, all finite positions,
satisfaction tables, and positive supports can be coded below
V_(c+N) for one fixed natural N. Take finite tuples as functions
on initial segments of ω and all tables as subsets of fixed finite
Cartesian products; do not use nested pairs whose depth grows with
the tuple length. Use natural-number formula codes and actual
set-structure satisfaction. A table checking the rank function on
V_c costs another fixed finite overhead, which may be included in N
or covered by a separate higher anchor. Ordinary rank recursion and
compositional satisfaction determine the tables uniquely. In a full
rank segment containing these objects and their needed products
and powersets, the existence test has the same value as in V:
every eligible witness fits, and every accepted witness uses the
actual full sets and their tables. **Only positive supports** need
this finite rank bound. The ranks of losing positions need not fit.

Equivalently the test is Δ₀ *relative to named rank sets*
containing the input structures, tables, and their bounded search
spaces. For Σ₁-elementary transport one can recover the rank-set
anchors as follows. With a finite margin on both sides, membership
in V_d is expressed by the existence of a transitive set containing
the tested point and a rank assignment taking values below d. The
verification is bounded: values are ordinals, are strictly above
member ranks, and every smaller ordinal is at most some member
rank. A single table for the whole named V_d maps its members inside
V_j(d). A second Σ₁ assertion, that a point outside the named
V_d has a rank witness below d, is false and remains false. The
finite margin guarantees that every missing true low-rank point
would supply such a witness. Hence j(V_d)=V_j(d). Relativizing an
arbitrary formula to these named sets makes its quantifiers bounded,
so restriction to those sets is fully elementary. There is no
assumption of preservation of arbitrary powersets by a bare Δ₀ map.

## 2. The two-pad ground ImageSys

Take a carrier of nonzero limits of limit ordinals below an ordinal
ceiling. For two distinct carrier points d<c we have d+ω<c.
A shaped list x_0<...<x_n=c, n≥2, with 0<l≤n sets
e=x_(n-l). The fact at step l asserts a pinned virtual elementary
map K:V_(e+pad)→V_(c+pad), fixing all ordinals below x_0 and
taking x_i to x_(i+l) for i≤n-l. Choose one positive finite
step-one pad LOW and a finite HIGH pad for l≥2, with HIGH larger
than LOW plus all overhead in §1. The choices may be increased
once for the entire system. Use whole elementary maps here, or
the anchored local variant discussed in §1. All facts are in V.

* **Reflect.** A finite test F below c has finitely many positive
  facts because of strict shape. State that the increasing test
  tuple lies below c, is in the carrier, meets the fixed and
  prescribed pins, and realizes those facts. The parameters are
  c=K(e), the fixed ordinals, and pin images. Every tested fact has
  top d<c, so both of its possible pad choices and the verification
  data are below c, even in the low view. Pull back the finite
  existential statement. The old facts about the resulting points
  have their true ground meaning because the images are below e.
  Extend this assignment outside the tested set arbitrarily.
* **Pointer.** The step-three six-entry map sends its first triple
  to its last triple. The old step-one predicate at the source cap
  and the new step-one predicate at the target cap are readable
  **inside the HIGH pads**, since these strictly cover LOW and
  its support-table overhead. Apply elementarity to this low fact.
  A one-pad definition would not give this argument at the cap.
* **Singleton interpolation.** For a suitable odd row, l≥2;
  let t be strictly between the last left pin and e, and let
  y=K(t). Then y is in the right gap strictly before c. Keep K
  for the longer odd row and restrict K to V_(t+HIGH) for the
  intermediate even row, with target V_(y+HIGH). These restrictions
  lie below the original caps by spacing. The two required facts
  follow, with the identical pin cut. There is no demand to act on
  the graph of another embedding.

Lean checks the reduction from singleton interpolation to the image
axiom (`ReflectionCompletion.ImageSys.ofSingleInterp`), and the
chain-local version (`ReflectionCompletion.ranked_of_chainSingleInterp`).
The full route uses `ReflectionCompletion.ranked_of_imageCert`.
The transported certificate assigns one strictly smaller top at every
actual recursive call; unchanged ordinal *rank values* on neutral
edges are not used as a decreasing measure. Completion preserves the
new, already lowered top.

## 3. One finite critical orbit certifies the seed

Put B=L+1. A virtually B-huge* witness is an elementary
j:V_α^V→V_β^V in some set-forcing extension with
κ_0,...,κ_B<α, where κ_0=crit(j), κ_(i+1)=j(κ_i).
We use κ_(B+1)<β only in the target. The finite tuple of
ordinals belongs to V whether or not an infinite sequence does.

Each κ_i is a nonzero limit of limit ordinals. The first moved
ordinal is neither a successor nor the next limit above a fixed
smaller ordinal; the property propagates by its bounded ordinal
definition even at a target-only point. Also κ_0>ω² since ω² is
the first nonzero limit of limits and is fixed if in the domain.
The first critical point is additively indecomposable: a
decomposition as a sum of two fixed smaller ordinals would be fixed.
The arithmetic witness for such a decomposition fits below the
next critical point. Indecomposability is readable even at a
target-only limit point ξ: every sum of two ordinals below ξ
is below ξ, with a correct ordinal-addition witness. When a
sum is below ξ, its graph can be coded with fixed finite overhead
below ξ. No overhead above ξ is needed to propagate this property.
Therefore δ_i=κ_i+ω² and δ_i+ω sit below κ_(i+1);
each δ_i is in the spaced carrier, and j(δ_i)=δ_(i+1)
for i<B. The additional space lets the rank and support tests at
tops κ_i or δ_i be read below κ_(i+1).

Every consecutive chart list κ_a,...,κ_(a+n) of length at
least 3, with a+n≤B, is a fact of every positive step l≤n:
compose the ordinary restricted maps j a total of l times on a
suitable rank segment to get the interval starting at 0, then
transport its **ground existence formula** by j a times.
Every application except the last reads a formula bounded below
κ_B, hence in the source. On the last step it suffices that the
image formula fit in the target. Composition likewise uses only
source ranks up to each last application and a target rank on that
application. There is no Laver self-application.

For the nonconsecutive rows, let a be a suffix threshold, let R
be the current largest index, and shift the suffix by d>0 with
R+d≤B. If a≤R, choose the interval of interleaved points
κ_0,δ_0,...,κ_N,δ_N with N=R+d-a. The restricted composition
j^d moves it by 2d places, giving a high-step fact whose caps
are δ_(N-d) and δ_N. Transport its ground formula by j a times
using the same one-way rule. Its new caps are exactly δ_R and
δ_(R+d), first pin κ_a. It fixes all earlier critical points
and sends κ_i to κ_(i+d) for a≤i≤R. The fact being moved
has top at most κ_R, strictly below δ_R; its codes fit in the
source, and the result fits below the image cap. This moves the
whole suffix while keeping the earlier points, with the step
unchanged. Start from the consecutive list with the desired first
index and fix the gaps left-to-right. Each suffix move fixes the
already matched entries; the remaining suffix is consecutive and
never overshoots the final tuple. This finite argument is checked
in `ReflectionCompletion.SuffixTransport.all_lists_bounded`,
with certificate/rank adapters `seed_cert_bounded` and
`ranked_of_bounded_suffix`.

For any valid P, use κ_0,...,κ_B as the chart. The seed uses only
these indices but the carrier can contain **all** spaced ordinals
below κ_(B+1). Reflection and interpolation remain inside
the carrier. Thus the certificate covers all later raw calls,
including rows or tapes of unbounded finite length. Everything in
the certificate and the resulting ordinal rank proof is a ground
object. No postulated ground map, or common forcing extension for
all row witnesses, is needed.

## 4. What strength is and is not reduced

Use [Gitman–Schindler, Definition 2.3 and Theorems 4.12–4.14][GS].
No single virtual critical point or infinite coherent orbit is
needed. For each n, an (n+2)-iterable cardinal supplies the needed
finite witness in its V_κ. An ω-iterable κ therefore gives a
transitive set model V_κ of ZFC plus all these finite virtual-height
assertions. The raw call relation is arithmetic on finite codes;
the model's ordinal rank evidence remains well-founded in V.
The finite virtual hypotheses also pass to L by Theorem 4.12.
This compares sufficient hypotheses, not the strength of I-1.

There is a useful no-shortcut check on the Σ₁ proposal. An
anchored Σ₁ map with arbitrarily long finite critical orbits
already yields arbitrarily high finite **ordinary** virtual rank
maps: take one more orbit point than needed, clip to a padded
V_d just above the last required source point, and relativize
formulas to the named rank sets (§1). Thus weakening the *outer*
elementarity while still requiring full rank anchors and the same
unbounded finite orbit does not lower the sufficient theory.
Standard remarkable/virtually supercompact and virtually Shelah
for supercompactness witnesses move their critical point past
their source height, so those witnesses do not themselves supply
even a two-move interior orbit. This does not disprove an indirect
construction from those principles. An actual weakening would
replace full ground-rank anchors by, e.g., just the requisite
finite orbital shifts of the canonical ordinal diagrams.

## 5. Qi's numeric f follows; Laver F does not yet follow

[Qi v5, Definition 2.24][Qi] selects zero, noncopyable deletion,
successor iteration, a single positive E(m), or M. The raw classifier
and call operations are the same clauses. Induct on a proof of
`HasRankRaw`: all recursive subpatterns are ranked, including every
positive E child. At a successor, the deleted subpattern's
numeric evaluator is total on **every positive input**, and each
evaluation returns a positive integer, so iterate it 2^m times
even though the inputs change. This proof yields a unique finite
computation and termination of depth-bounded search; it does not
need the lined witnesses in Qi's Theorem 2.25. The result is
`QiEvaluator.eval_total_of_general_i1`, with executable fuel
checks and a soundness theorem.

Laver's F(n), in Qi's introduction, instead counts critical
points in the algebra generated by membership-embedding application
and composition, below the n-th point of a critical sequence.
The proof above neither supplies a bound on that search that
certifies its completeness nor constructs rank-preserving
simulations of the application algebra. Totality of f therefore
does not by this argument imply totality of F or Qi's more
structured Laver-table-yarn functions. The full Carlson/Lineages
ordinal calibration is likewise separate. The
[finite-table interface](I1-G36-LAVER-F-INTERFACE.md) records
the precise nonzero-word target for F and Dougherty–Jech's
previously known nonvirtual finite n-huge upper bound. The
virtual/finite-iterability hypothesis of this article has not
been shown to give those finite separations.

[GS]: https://victoriagitman.github.io/files/virtualLargeCardinalsEdited.pdf
[Qi]: https://arxiv.org/html/2501.06733v5
