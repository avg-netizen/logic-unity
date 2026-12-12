# Track C — Collatz

T(n) = n/2 for even n, (3n+1)/2 for odd n. σ(n) is the number of steps to reach 1.

## The problem

The assessment offered two routes: a well-founded invariant valued in something coupling
ℝ, ℤ₂ and ℤ₃ under which 3n+1 visibly descends, or an independence theorem in the
Paris–Harrington / Goodstein line. The decision for this track is which of these can be
worked at all, and what a candidate invariant has to look like before effort is spent on
it. Round 1 settles the first and narrows the second. Details and proofs:
[notes/C-R01.md](notes/C-R01.md).

## Finding 1: Goodstein-style independence is not available for 3n+1

Paris–Harrington and Goodstein are shown unprovable in PA by growth: PA proves a Π₂
sentence only if its witness function is bounded by a PA-provably total function, and
theirs are not. For Collatz the witness function is σ. Every computed orbit and the
standard stochastic model give σ(n) = O(log n). If that is right, then

- the growth method cannot show Collatz unprovable in any theory that proves the totality
  of n ↦ C·log n, which is every theory in sight;
- Collatz is then equivalent, in truth, to the Π₁ sentence "every n reaches 1 within
  C·log₂ n steps", and that sentence implies Collatz in PA. So if PA does not prove
  Collatz, PA fails to prove a true Π₁ sentence — the kind of unprovability known
  naturally only for consistency statements, not for combinatorial growth.

So the suggestion that Collatz might "exceed PA's reflection strength" in the Goodstein
manner would require σ to outgrow every PA-provably total function, against all evidence.
PROVED as stated (it is two lines; C-R01 §2). The lineage's independence machinery does
apply one level out, to *generalized* Collatz maps, where termination is Π₂-complete
(Kurtz–Simon; LITERATURE memory). That gives a real foothill, question C-Q1 below.

## Finding 2: what an invariant cannot be

- **C-L1 (PROVED).** No V(n) = c·log n + (bounded function of n), c > 0, decreases along
  orbits. Positive integers n = 2^k·m − 1 climb for k consecutive steps by a factor 3/2
  each; they shadow the 2-adic fixed point −1. In particular V(n) = log n + φ(n mod M)
  fails for every M and φ. EXECUTED witnesses for seven moduli.
- **C-L2 (PROVED).** There is no finite-state abstraction of T that is deterministic and
  sees parity: no map from the positive integers to a finite set S such that the state of
  T(n) and the parity of n are functions of the state of n. (It would leave only |S|
  parity sequences, and distinct integers have distinct ones.)

Together: any nondeterministic finite abstraction (residues mod M) contains the shadows of
all 2-adic orbits, including the ascending ones, and any potential within bounded distance
of log n is defeated by them. An invariant has to use unboundedly many low bits (the
parity future) *and* the high bits (the size) of n, jointly. That is what "coupling ℝ and
ℤ₂" has to mean, as a requirement, and it rules out the first things one would try.

## Finding 3: the discrimination battery

Any proposed invariant or argument must fail on the neighbours where the statement is
false. EXECUTED (`results/collatz_round1.json`):

| Map | Mean drift (log₂/step) | Orbits of n ≤ 30000 | Cycles found (least element : length) |
|---|---|---|---|
| (3n+1)/2 | −0.2075 | all descend | 1 : 2 |
| (3n−1)/2 | −0.2075 | 99.99% descend | 1 : 1, 5 : 3, 17 : 11 |
| (3n+5)/2 | −0.2075 | 99.96% descend | 1 : 3, 5 : 2, 19 : 5, 23 : 5, 187 : 27, 347 : 27 |
| (5n+1)/2 | +0.1610 | 95% exceed 10³⁰ or run 2000 steps | 1 : 5, 13 : 7, 17 : 7 |
| (7n+1)/2 | +0.4037 | 99.6% exceed 10³⁰ or run 2000 steps | 1 : 3 |

The first three have identical drift and nearly identical statistics. An argument that
cannot tell +1 from −1 or +5 proves something false. Since 3n−1 on the positive integers
is 3n+1 on the negative ones, this is the same as saying the argument must use that n > 0.

## Finding 4: the height is not the difficulty

If Collatz is true its natural rank is σ, with values in ω. Goodstein needs ε₀ and is easy
once ε₀ is in hand; Collatz needs only ω and is hard. The difficulty is not how *tall* the
well-order is but how *complicated* the rank function is: σ is not computable from any
bounded window of n (C-L1, C-L2). This moves Collatz off the ordinal axis that Track A
measures and onto the axis Track B is about — the cost of describing and verifying a
certificate. See BRIDGES B2, and the experiment below.

## Finding 5 (round 2): what a termination proof by interpretations cannot be

In the Yolcu–Aaronson–Heule rewriting system 𝒯 ([notes/C-R02.md](notes/C-R02.md)):

- **Theorem P (PROVED).** The rules admit a closed walk in digit counts through every
  rule. So no potential that depends only on how many of each digit a string contains can
  decrease under any rule without increasing under another — whatever its values (numbers,
  vectors, ordinals of any height) and whatever its form. This excludes additive weights,
  ordinal weights under natural sum, and all interpretations with commuting digit maps,
  in every dimension.
- **Theorem L (PROVED / EXECUTED).** No dimension-one natural interpretation can be the
  first step of a proof, in any of the paper's proof modes. The obstruction is carried by
  the odd step t▷→2▷ and the rules f1→0t, f2→1f, in agreement with the paper's Table 1.
- **Theorem U (PROVED, round 5; [notes/C-R05.md](notes/C-R05.md)).** No interpretation by
  upper triangular matrices with unit diagonal works, in any dimension: layer by layer the
  entries add along a string and are forced to zero. These are the polynomially bounded,
  non-commuting interpretations. In dimension 2 the wider triangular class with diagonal
  0 or 1, and all interpretations with entries ≤ 2, are excluded by computation.
- **Theorem K (PROVED with executed certificates, round 6;
  [notes/C-R06.md](notes/C-R06.md)).** No triangular interpretation with diagonal in
  {0, 1} works in dimension ≤ 8, with real entries and any number of states of jump
  number ≤ 8. The certificate is a Collatz orbit: ◁f⁷tt▷ (515) derives ◁f⁹tt▷ (2051), the
  same string with a longer block, and every potential of the class is at least as large
  on the longer string (pumping lemma).
- **Theorem G (PROVED, round 6).** In every dimension, a digit rule can be strict only if
  an intermediate state loops on the digits concerned.
- **Theorem S (PROVED, round 7; [notes/C-R07.md](notes/C-R07.md)).** 𝒯 is self-embedding
  (◁202▷ derives ◁20202▷), so no interpretation in which the digits dominate the identity
  works, in any dimension and with any growth. Contains Theorem U.
- **Theorem N (PROVED with executed certificates, round 7).** No natural matrix
  interpretation of dimension ≤ 3 works, with no assumption on the matrices: powers of a
  natural matrix with first entry ≥ 1 satisfy A^(n+c) ≥ Aⁿ for n ≥ d − 1 and
  c = lcm(1..d−1), and orbit pairs with the right period exist (47 → 425, 31 → 283).
  Contains Theorem L and closes general dimension 2.
- **Open:** natural matrices in dimension ≥ 4 (needs a pair or cycle with exponent
  difference divisible by 6); triangular with diagonal in {0, 1} in dimension ≥ 9; all
  dimensions (the paper's question). All are instances of LU-C-C2.

## Finding 6 (round 3): the sieve is the proof

On a plain CNF of DESC(k, J) with DRAT proofs checked by drat-trim
([notes/C-R03.md](notes/C-R03.md)): CaDiCaL's refutations have 6 to 12 conflicts per sieve
survivor for 8 ≤ k ≤ 20, unchanged when the horizon and width are relaxed; and the sieve
tree is itself a resolution refutation, most leaves closing by unit propagation and the
rest at a cost that grows slowly with k. Refutations of size about 10·S_k therefore exist
and are checked. That nothing shorter exists in resolution is conjecture LU-C-C1.

## Finding 7 (round 4): what a lower bound has to price

Testing LU-C-C1 ([notes/C-R04.md](notes/C-R04.md)): with two solvers and k up to 22 the
refutations keep 5 to 12 conflicts per survivor, drifting down toward the sieve's own
one-to-two and not below. Survivor orbits hardly merge (1.07 per distinct value), so
sharing sub-proofs cannot beat the sieve by more than a constant. And the number of cases
is not the obstacle: a handful of cubes with a late witness step covers everything (7 at
k = 11 against 155 sieve leaves) — but closing even one such cube costs about 6·2^k
conflicts, more than the whole sieve. A lower bound must price the closing of a case.

## Requirements on a candidate

- **Q1.** Uses unboundedly many low and high bits jointly (C-L1, C-L2).
- **Q2.** Fails on 3n−1, 3n+5, 5n+1 (Finding 3).
- **Q3.** Is checkable locally: V(T(n)) < V(n), or descent within a bounded number of
  steps, must be verifiable without running the orbit. Otherwise V = σ qualifies and
  nothing has been done.
- **Q5.** Reads digit positions, not only digit statistics (Theorem P).
- **Q4.** Names the arithmetic of 2 and 3 it uses. Generalized Collatz maps are
  undecidable (Conway), so a method that never uses the specific pair is wrong.

## Candidates and seeds

- **D1. Two trees.** An odd step n ↦ (3n+1)/2 is the move to the *unique child* of n in
  the base-3/2 numeration tree (parent of N is ⌊2N/3⌋); an even step is the move to the
  *parent* in the binary tree. EXECUTED for n ≤ 10⁵. Depth in either tree is log n up to a
  bounded error, so by C-L1 depths alone are useless; the information is in digit
  patterns. Seed: read Collatz as a statement about the pair (binary expansion, 3/2
  expansion). The 3/2 language is known to be badly behaved (Akiyama–Frougny–Sakarovitch;
  LITERATURE memory), which may be the same difficulty in other clothes — to be checked.
- **D2. Interpretations.** Yolcu–Aaronson–Heule encode Collatz as termination of a
  mixed binary–ternary string rewriting system and search for matrix interpretations by
  SAT; weakened variants are proved, the full system is not (LITERATURE read: abstract).
  This is the existing form of "mixed-base well-founded invariant". C-L1 and C-L2 say what
  any successful interpretation must encode; whether they give an impossibility result for
  interpretations of bounded dimension is question C-Q2.
- **D3. Proof complexity of bounded Collatz.** DESC_k: "every n < 2^k drops below itself
  within J_k steps" is a tautology of polynomial size in k. The residue sieve proves it
  with about 2^(0.95k) cases asymptotically (EXECUTED: exact counts to k = 60, where the
  count is 2^(0.85·60); the limiting exponent H(log₃2) = 0.9499 is a hand large-deviation
  estimate, not a computation). A proof system that could express a genuine invariant would prove
  DESC_k in polynomial size. So proof-size lower bounds for DESC_k in a system S say "no
  invariant expressible in S", and this is a place where Tracks B and C are one question.
  Pilot in C-R01 §5.

## Questions

- **C-Q1.** What is the smallest generalized Collatz map (fewest residue classes, or least
  modulus) whose termination is unprovable in PA? Kurtz–Simon applied to Goodstein gives
  some such map; the interest is in how small, and in what happens between it and 3n+1.
- **C-Q2.** Is there a dimension bound d(k) such that no matrix interpretation of dimension
  below d(k) proves descent for all n < 2^k?
- **C-Q3.** What is the resolution (or bounded-depth Frege) proof complexity of DESC_k?

## Next steps

(Done: excluded — position-blind potentials; interpretations in which f, or 1, or both of
0 and 2 dominate the identity (any dimension, reals); **all real matrix interpretations of
dimension ≤ 2**; natural matrices of dimension 3; triangular-{0,1} of dimension ≤ 8;
interpretations meeting either end condition of C-R11 (any dimension, reals); real
interpretations of dimension 3 with an isolated intermediate state (C-R12).
In Lean: four certificates, Theorems S, U, P, N (d ≤ 3), the marker theorems, the end
conditions, `Target_Dim2General`, the escape example, the restriction theorem in every
dimension and the first-entries lemma — see [notes/C-R13.md](notes/C-R13.md) and
`lean/README.md`.)

0″. **Where triangular dimension 4 stands (2026-12-10, after C-R17 §§8–11 and C-R18).**
   Settled: equal binary diagonals (d ≤ 5, `triangular_equal_binary_diagonal`), unequal
   states dead after normalizing (d ≤ 5, `triangular_dim5_dead_unequal`), kind (B) with
   f_i > 1 at the lowest enterable position, kinds (A)/(C) in dimension 2 and whenever
   alone. Remaining (`triangular_dim4_residual`): a live unequal state of kind (B) with
   f_i ≤ 1 or with an enterable state below it, or of kind (A)/(C) with a live
   companion. Lanes on both (C-isolate, C-companion).
0′. **Dimension 4** (C-R17, [notes/C-R17.md](notes/C-R17.md)): the combinatorial half is
   done in every dimension and kernel-checked in degree 4 (`no_strict_of_bitDegree4`);
   what remains is the algebraic half, `BitDegree I 4` under strictness. Upper
   triangular with equal binary diagonals: done for d ≤ 4.
0. **Dimension 3 over the reals: DONE** (C-R16, [notes/C-R16.md](notes/C-R16.md):
   `dim3_no_strict`; also dimension 4 with an isolated state). Next: general dimension
   4 (which steps of the proof are dimension-specific is listed in C-R16 §5), and the
   bit-polynomial certificate as a method (degree ≤ d under which hypotheses?).
1. **(closed by C-R16)** Dimension 3 over the reals, residual region (LU-C-Q5′ after C-R14,
   [notes/C-R14.md](notes/C-R14.md)): a strict rule forces s < 0 and d < 0 for the
   leading block of D_f; open exactly there. Route proposed by the lane: a flow of
   several suffix differences with the sign pattern −, +, −, + at exponents of one parity
   (`dim3_no_strict_of_even_comparisons`).
2. **Triangular real dimension 3**: DONE (C-R14, `dim3_upper_triangular_real`).
   **Triangular, every dimension** (C-R15, [notes/C-R15.md](notes/C-R15.md)): the
   method is a theorem in every dimension (`triangular_no_strict_of_chain`: d + 1
   derivations of alternating direction between p uʲ x and p uʲ y exclude dimension d),
   and the certificates are missing: three alternations of length 4, none of length 5
   within the searched bounds. Needed: a structural source of alternation, or another argument.
   **Restriction**: one isolated state in any dimension is done (C-R13); a set of
   states closed under successors is not.
3. **Lean:** the general pumping lemma LU-C-L5; the characters lemma LU-C-L6.
4. **All dimensions** (LU-C-C2) by a structural family, not by search.
5. **LU-C-C1** only with an analytic strategy.

### Note on real dimension 3 (2026-12-09, from A-R17 §4; no round)

The dimension-2 step generalizes to one scalar inequality, l·(I − E)·δ ≥ 0 (δ = D₂K − K
on the intermediate states, E the intermediate block of D_f, l the intermediate part of
the first row of D_◁), from ◁2▷ → ◁ft▷ → ◁f2▷ and f▷ → ▷. Dimension 3 needs two
independent ones. Not found. A next attempt should start from the list of all
derivations of length ≤ 6 from ◁d▷ and ◁dd′▷ and the row vectors they put in place of l.

## What would end the track

Nothing closes Collatz here. The track ends as a contribution if C-Q2 or C-Q3 gets a
theorem (a class of invariants or proofs provably insufficient), or as a dead end if D1–D3
produce only restatements.

## Structural update — 2026-12-10 (C-R21)

The corank-one radix theorem proves rank(FC)=rank(TA) in every finite dimension over
every field, assuming all five digit ranks are n-1, the six exact leading equations,
and rank(F^2)=n-1. This is a complete hand proof; no new Lean check is claimed.

For strict exact-leading real dimension four, the inherited reduction therefore
forces rank FC=rank TA=rank TB=rank CF=2, together with their equal products BF and BT.
Both unequal FC/TA branches are excluded. If rank(FB)=rank(AT)=3, rank(T^2) must be two.
The common rank-two case, the marked scalar finite-difference question, and the
non-exact-leading original signatures remain open. The existing weak diagonal model
satisfies the stronger rank conditions, so strictness must enter any further exclusion.

### Marked scalar update — C-R22

The diagonal-digit subcase is now excluded in every dimension: weak orientation
forces marked bit degree at most one, and the standard first-entry bounds allow
the inherited moment obstruction to exclude every strict rule. This includes
arbitrary nonnegative affine columns and arbitrary nonnegative marker matrices;
it needs neither ranks nor ExactLeading. The new deduction is a complete,
independently reviewed hand proof.

For arbitrary leading blocks, the finite conditions l F^a(T-F)=0 for 0<=a<d
already imply that same marked degree bound. The next structural target is a
marked scalar constraint in the original nonnegative coordinates for the
non-diagonal common rank-two residual. Rank-two images and corank-one quotients
alone do not preserve the ordered strictness data.

## Continued frontier — C-R23 and C-R24

C-R23 rules out every exact-leading interpretation whose augmented reachable and
observable quotient has dimension at most three, in any original dimension. In
dimension four strictness therefore requires full augmented reachability and full
observability; digit-prefix and column words of length at most three suffice for
the finite pairing test. For a digit or right-marker strict rule, suffix-difference
reachability is already full without e_0 augmentation.

In the common-rank-two family, either all digits preserve U=im F=im T, or
A kills ker F and T,B,C share an invariant kernel line. Strictness excludes a
same-sign generator of that common line; a remaining example in this branch must
have a mixed-sign generator observed by the initial marker row.

C-R24 supplies the exact full-matrix scalar target. With homogeneous F and
E=T-F, start from the right-marker reachable span W_0 and iterate
W_(k+1)=sum_(a<5) F^a E W_k. The stationary space W_5 must be visible to the
left marker under strictness. If it is invisible, marked degree is at most four
and the existing moment certificate excludes every strict rule. Every finite
uniform degree bound already suffices; a strict candidate must have infinite
degree. The rational weak countermodel in C-R24 shows that left annihilation
alone is too strong to follow from the current weak/rank hypotheses.

The remaining task is to combine positivity, the kernel dichotomy and the full
affine/marker inequalities to eliminate that visible stationary space, or obtain
another strict scalar contradiction. The finite span test is a decision procedure
for a given rational candidate, not a universal exclusion of the residual family.

## Formalization update — mixed ranks and marked degree

C-R21's real dimension-four mixed-rank equality and strict common-rank-two
consequence are Lean theorems. C-R22's diagonal-digit degree-one and no-strict
conclusions are Lean theorems in every dimension, with arbitrary affine
columns and marker matrices. C-R24's generic difference-space recurrence and
finite-degree dimension bound are Lean theorems over arbitrary fields; the
exact MatrixInterp adapter gives finite-degree exclusion in dimension at
most four and infinite marked bit degree for every strict dimension-four
candidate.

The remaining formal tasks include the bounded-word description in C-R23,
the arbitrary-field and dimension generalizations of C-R21 and C-R25, and the
finite-power/bounded-word details connecting C-R24's rational implementation
to its proved dimension dichotomy. These are formalization obligations in
addition to the open general non-diagonal dimension-four problem.
See [the verification coverage](../../lean/verification/README.md).

[C-R25](notes/C-R25.md) rules out the common-kernel branch with `A(ker F)=0`
by descending `TB = CF` to a quotient on which the left side is invertible
and the right side singular. In the surviving exact-leading rank-two family,
all digits preserve `U = im F = im T`. Both binary maps restrict to
automorphisms of U and `T − F` maps the leading space into U. Over the reals
in dimension four, the three rank-two ternary restrictions have a common
kernel line and a common image plane, both preserved by the binary maps.
Control of the marked difference space must also account for the affine
columns and the original nonnegative comparisons.

[C-R26](notes/C-R26.md) checks the common binary image and all stated mixed
ranks for strict exact-leading real dimension-four interpretations. The
theorem applies directly to the leading blocks of `MatrixInterp 4`.

[C-R27](notes/C-R27.md) checks the four-dimensional lower bound for the
observable quotient and gives full reachability and observability in
ambient dimension four. When a digit or right-marker rule is strict, the
reachable subspace is generated by marked suffix differences alone. A
common invariant ternary-kernel line with nonzero binary-zero action
must have mixed-sign generators under strictness. The remaining exact-leading
case requires a marked comparison that also works for such a line.

C-R28 checks the common ternary kernel and image in the strict real
dimension-four exact-leading family. All three ambient ternary kernels
equal a line in U, and the three maps take U onto a common plane in U.
Both binary maps carry the line and plane onto themselves. The line
satisfies the mixed-sign conclusion of C-R27. If ternary zero sent the
common image into the kernel, the leading product A³F would be zero,
contrary to its positive first entry. [C-R28](notes/C-R28.md)

C-R29 checks a strictness exclusion in the two other geometric cases.
A fixed binary zero followed by one ternary digit gives a degree-one
marked prefix model on the plane. A fixed binary zero followed by two
ternary digits gives a degree-zero model on the incident line. Exact
rewrite certificates cancel both models, including the affine offsets.
This excludes every strict exact-leading real dimension-four
interpretation and therefore every strongly connected one. The reducible
non-exact-leading cases remain open. [C-R29](notes/C-R29.md)

C-R30 shows that at least one component of any strict candidate must
support nonzero words with arbitrarily many binary differences. This
component has a singular binary-zero or ternary-one block. A source
singleton contributes at most one extra leading difference when its
binary scalars agree, as required by strictness. The `3+1` source case
with both binary zero and ternary one regular on the three-state block
is excluded. The rank bounds and scalar constraints force the
ternary-one block to have rank two throughout the strict `3+1` source
residual. [C-R30](notes/C-R30.md)

C-R31 checks the structure of a persistent two-state component with
both binary digits invertible. Its three ternary digits coincide, and
the ternary image and kernel are complementary lines. Binary action
agrees on the image, and persistence comes from disagreement on the
kernel. In a component of any size, regular ternary one forces the
binary digits to be singular together. [C-R31](notes/C-R31.md)

C-R32 checks that a regular-binary three-state complement of a source
singleton can support strictness only when the common ternary kernel
line complements the common image plane. The binaries must disagree on
the kernel line, while two differences annihilate the plane. The
nilpotent ternary case is excluded by strong connectivity, including
when the distinguished coordinate is on the singleton.
[C-R32](notes/C-R32.md)

C-R33 excludes strictness with a source singleton and two regular
binary digits on its three-state complement. A one-trit pad gives a
quadratic model in the binary prefix bits, and an exact rewrite
certificate cancels the model. If binary zero is singular on that
component, its rank and square rank are both two. On the sink side, a
nonzero ternary-one scalar forces equal binary diagonals and puts
persistence on the three-state complement. A persistent two-state
component must have singular ternary one, regardless of its binary
ranks. [C-R33](notes/C-R33.md)

C-R34 excludes singular binary zero with regular binary one on the
three-state source complement, using a fixed binary-zero pad. Thus
binary one must be singular throughout the strict source case. On the
sink side, the left-trit certificate excludes the regular-binary case
with equal singleton binary diagonals. When all three trit diagonals
vanish on the sink, strictness forces persistence on the complement.
A quadratic two-right-trit model is available when both binary
blocks on that complement are regular. [C-R34](notes/C-R34.md)

C-R35 excludes every three-state complement of a source singleton.
When both binaries are singular, they share an image plane and the
fixed binary-zero and trit pad gives a linear prefix model. It also
excludes every regular-binary sink, using two middle trits for unequal
singleton diagonals. Any strict `3+1` candidate therefore has a sink
singleton and persistent differences on a three-state component with
a singular binary digit. [C-R35](notes/C-R35.md)

C-R36 excludes the remaining singular-binary sinks, completing the
`3+1` exclusion. With one singular binary the proof pads on the left
for matching diagonals and on the right for unequal diagonals. With
two singular binaries the proof uses the existing trit certificates
or descends to a common-kernel quotient. Every strict candidate now
has leading support components of size at most two.
[C-R36](notes/C-R36.md)

C-R37 excludes the entire `2+2` leading support partition. A
persistent two-state minor with a singular binary has commuting
binaries, and suitable trits annihilate the difference on both sides.
With one finite component a single pad suffices. With two persistent
components two pads give a linear marked model, which three exact
route balances exclude. The remaining partitions are `2+1+1` and
`1+1+1+1`. [C-R37](notes/C-R37.md)

C-R38 excludes terminal runs of persistence in every all-singleton
ordering. A strict candidate must have a digit-support path from an
unequal binary diagonal to a matching one. The four remaining
ordered patterns have split-prefix bounds with two separate
difference thresholds. For `2+1+1`, three-block filtration excludes
an end-position pair when both singletons have matching diagonals. [C-R38](notes/C-R38.md)

C-R39 supplies a finite version of the difference-space criterion over
every field. In dimension `n`, the reachable seed space is generated by
words of length at most `n-1`, and the layer with at least `k` differences
by such words of length at most `n*(k+1)-1`. For the original homogeneous
matrix interpretation, bit degree at most `D` is equivalent to vanishing
of the marked coefficients with more than `D` differences and mask length
at most `(d+1)*(D+2)-1`. Thus every strict real dimension-four candidate
has a nonzero original coefficient with at least five differences and
mask length at most 29. This is a coefficient bound, not an orbit-length
bound. The Python basis implementation remains separately unverified.
[C-R39](notes/C-R39.md)

C-R40 reduces a strict candidate with a supplied ordered `2+1+1` decomposition to `Q P N`,
`N Q N`, or `N P Q` in matrix application order. Here `Q` is the actual
two-state class, while `N` and `P` are matching and unequal singleton
binary diagonals. Both adjacent block boundaries must contain positive
digit entries. A middle pair must be persistent, and one interior trit
gives both mixed vanishing thresholds `(2,1)` and `(1,2)`. The end-pair
results impose no persistence condition on the pair.

The full affine split expansion also bounds the offsets in the ordered
singleton cases `NPNN`, `NNPN`, and `NPPN`, with thresholds `(1,3)`,
`(2,2)`, and `(1,2)`; anchored suffix differences keep the sharper
leading thresholds. These are conjunction cutoffs, with both mask counts
required. Closing rewrite balances for the three ordered pair patterns
and four singleton patterns remain open, as does the extra-right-pad
offset refinement for `NPNP`. [C-R40](notes/C-R40.md)

## 2026-12-11 — Constraints on the singleton residual

[C-R84](notes/C-R84.md) isolates a direct support cover from the
unique unequal binary coordinate to a matching one. If all such
receivers have positive common binary and middle-trit diagonals, each
must have binary scale at least that of the larger unequal digit.
Test equality and zero diagonals separately. The first case forces
the corresponding digit entry on the cover to vanish. The second
case evades the positive bound. The general strictness question in
real dimension four remains open.

## 2026-12-11 — X0016 · Singleton blocks adjoining a two-state component

[C-R85](notes/C-R85.md) removes the commuting singleton block in
both finite t-zero orders. In QPN the terminal binary scale must
strictly exceed the middle f diagonal. Target the remaining
noncommuting cases by using the sign of the off-diagonal commutator
together with the directed radix inequalities. In NPQ the link
direction is reversed.

[C-R86](notes/C-R86.md) bounds both positive middle scales in regular
QPN by the common terminal binary scale. When a bound is attained
the corresponding binary link vanishes. All three ternary links
must be positive. Test the equality cases against visibility and
the strict cases against the quantitative link bounds. The three
end-pair profiles and isolated singleton residual are still open.

## X0018 — 2026-12-11

[C-R87](notes/C-R87.md) excludes the matching end pairs and the
finite QPN branch with all middle trits zero and F(T−F) = 0 on
the pair. [C-R88](notes/C-R88.md) bounds the matching sink and
the middle trit-zero scale in NPQ. [C-R89](notes/C-R89.md)
forces entrywise binary disagreement on a finite actual pair and
a common invariant line for all digits.

For the remaining nonmatching candidates, test affine balances using
the leading product L B R with B equal to trit one. Arbitrary trits
may occur among the masks. The vanishing thresholds count binary
differences only. Track the affine offsets separately and retain
the split fixed by the order. The three profiles of C-R83 still have
open cases. General real dimension four remains the target.

## X0019 · 2026-12-11

[C-R90](notes/C-R90.md) reduces the finite regular QPN case to
kernel replay of the 4,023-route balance of C-R75. The same one-sided
sharing applies to the nonzero left action with other middle profiles.
For zero middle t, [C-R92](notes/C-R92.md) reduces the leading cuts
to a nonzero rank-one product and scalar multipliers. Track those
scalars in the affine coefficients. In [NPQ](notes/C-R91.md) separate
the equality case u = 2 tr(F)/3, where six radix comparisons are exact,
from the strict bound and the singular pair. Real dimension four and
the singleton cases remain open.

## X0020 · 2026-12-11

[C-R93](notes/C-R93.md) covers singular NPQ. Separate the strict
bound in the lower form from equality in the upper form, where
(T−F)F = 0. [C-R94](notes/C-R94.md) fixes the detecting digit in
the left-annihilating QPN branch. Combine its formula for words
before a third difference with C-R92's scalar for trailing words
when testing the affine coefficients. The C-R90 regular balance
still needs Lean replay. General dimension four remains open.

## X0021 · 2026-12-11 · Track C parked

[C-R95](notes/C-R95.md) discharges the C-R90 premise for finite
regular QPN. The following gaps remain in the current approach.

* In QPN t-zero the middle d₀ diagonal must now be positive. When
  F(T−F) ≠ 0 the C-R75 tx witness requires a separate replay.
  When F(T−F) = 0, [C-R94](notes/C-R94.md) forces middle detection.
  [C-R96](notes/C-R96.md) reduces mixed marked tails to two bit
  increments and one multiplier. The offsets still require a balance.
* In NPQ t-zero the [C-R93](notes/C-R93.md) scale bounds leave
  strict inequalities and the allowed equality cases. The mixed
  QPN proof uses the pair as the input component. Reversing the
  order does not supply that projection argument.
* The singleton profiles NPNN, NNPN and NPPN remain unresolved.
  [C-R84](notes/C-R84.md) leaves positive receivers of sufficient
  scale and zero-diagonal exceptions in the isolated unequal case.

The real dimension-four exclusion remains open. Work is parked
at this checkpoint while the priority moves to I-1.
