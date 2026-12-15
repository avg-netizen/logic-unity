# I1-RN-SERIAL-CORRESPONDENCE-CHECKPOINT — effective serial correspondence

2026-12-14. Historical serial-only Candidate A / original R_n finite-code checkpoint.

**Current status:** the [compatible-boundary continuation](I1-RN-COMPATIBLE-BOUNDARY-CHECKPOINT.md) at [`ef3267b`](https://github.com/avg-netizen/logic-unity/commit/ef3267bd69252a23c6519cdf2dca56ad23e02858) proves a compatible serial/common-root/finite-iteration assignment with complete represented-value quotient ω²·2+ω, while isolating its still-unrealized next target limit. It also extends the L(1) mixed-stem reader and the gain-2 PN transport front. The [interacting checkpoint](I1-RN-INTERACTING-CORRESPONDENCE-CHECKPOINT.md) remains the historical record of the saturated V+C encoder and fixed-assignment reversal. A-R1032 has closed the numerical first-pair obligations. The contracts and receipts below retain their original serial-only scope.
Completed proof milestones:

- [a2f1bb4](https://github.com/avg-netizen/logic-unity/commit/a2f1bb43f107143b4f3b9ae8fbdcca0b771a64de): anchored serial minima and the sharp pure-R₂ target lower bound.
- [356172a](https://github.com/avg-netizen/logic-unity/commit/356172a8e851ccd55968bf501b48da0aa9bc45e3): effective original-code comparison, the compositional encoder, complete image quotients, and transport of simultaneous minima.

This checkpoint continues the
[original-code checkpoint](I1-RN-CODED-CORRESPONDENCE-CHECKPOINT.md).
The [full assessment](I1-RN-FULL-CORRESPONDENCE-ASSESSMENT.md)
retains the original programme-level completion contracts.

## 1. Completed components

| Task | General result | Completed memo |
|---|---|---|
| Anchored and serial minima | Every coverable finite serial composition of nonempty common-top blocks has a unique pointwise least positive cover; its complete vector obeys an anchored constructor law | [Serial minima](I1-RN-SERIAL-MINIMA.md) |
| Sharp first-target lower bound | Every proper pure-R₂ pair has source at least ε₀·ω and target at least ε₀·(ω+1); every source into a minimum target leaves a full ε₀ tail | [Sharp target bound](I1-RN-SHARP-TARGET-BOUND.md) |
| Effective one-pair comparison | Original one-pair-prefix codes have primitive-recursive comparison, value T+n, and complete value quotient ω | [Effective pair-tail comparison](I1-RN-EFFECTIVE-PAIR-TAIL.md) |
| Compositional correspondence | An explicit Candidate A unit-forest encoder has arbitrarily many distinct proper row-two targets; source rank and original value comparisons agree; the exact admitted image has primitive-recursive comparison and complete quotient ω² | [Compositional correspondence](I1-RN-COMPOSITIONAL-CORRESPONDENCE.md) |
| Original-code simultaneous minima | Exact positive-cover adapters transport the whole serial minimum vector to the encoded original codes and prove attainment of their unmarked values | [Compositional minima](I1-RN-COMPOSITIONAL-MINIMA.md) |

The results advance programme components 3, 6 and 8. They do not close the
unrestricted I-1, I-2, or II-3 contracts.

## 2. Source, encoder, and constructor semantics

The formal source is the existing `TrackA.UnitForest.U` calculus with
`HasRankU`. Let `ms` be a nonempty list of wrapper counts and let n be
a natural number. The source `source ms n` contains one ordinary wrapped
`pEp` root per entry, followed by n leaf roots. With k=`ms.length`,

    HasRankU (source ms n) (ε₀*k+n).

Every such source satisfies the existing hereditary `NoEmptyUnit` condition.
The list is a stack: cons adds a wrapped root to the right of the unit prefix,
before the terminal leaf tail. This constructor does not append a unit after
an arbitrary already-existing nonempty leaf tail.

The primitive-recursive encoder is

    encode ms n = serialCode k n.

It normalizes away ordinary-wrapper multiplicities. It is not a literal
injection of all source nodes into target points. The proved rank and
comparison invariance justify that normalization on this source class.
A general translation from arbitrary literal `RawBLP` tapes is not part
of the theorem; UnitForest's general Lemma M bridge remains outside its
formal statement.

The target is an original natural-number bit code with 3k+n points.
Each three-point block has the full forward row-one relation and one proper
row-two edge from its middle to its greatest point. Row two also contains
the diagonal. The n terminal points require only diagonal relations.
No required resemblance edge crosses between blocks. For k≥2, there are
multiple distinct proper row-two targets.

`serialCode_pattern` proves the original `pattern 2` axioms.
Existing original-code coverability supplies an actual positive cover in
every pure-R₂ presentation. No independent unbounded-pair supplier or
numerical first-pair witness is assumed.

These are positive-cover statements. Missing required edges are not
negative atoms, and covers may have additional semantic resemblance edges.

## 3. Original values and the complete ω² quotient

Write

    V(k,n) = canonicalValue 2 (serialCode k n),
    T_k = V(k,0),  k>0.

The value is the original unmarked least maximum. The proved laws are

    V(k,n) = T_k+n,
    T_1 = firstTarget rows,
    T_k+n < T_l  whenever 0<k<l.

Consequently, for positive k and l,

    V(k,n) < V(l,m)  iff  k<l or (k=l and n<m),
    V(k,n) = V(l,m)  iff  k=l and n=m.

The source ranks ε₀*k+n have the same comparison and equality laws.
`rank_value_lt_iff` and `rank_value_eq_iff` therefore preserve and reflect
comparison on the entire stated source class. The singleton case agrees
with the earlier symbolic ordinary-wrapper value `firstTarget rows+n`.

The separation proof uses limitness of the next proper row-two source.
All finite successors of the preceding block's top lie below that source.
This establishes strict separation of every finite tail from the next unit
block without a numerical formula for T_k.

`admit` recognizes exactly the numeric image

    { c | ∃ k>0, ∃ n, c=serialCode k n }.

It tries candidate unit counts below `size c+1` and reconstructs the code.
Both the encoder and this bounded recognizer are primitive recursive.
`test : ℕ×ℕ → Bool` compares original codes, with the proved specification

    test (c,d)=true  iff  canonicalValue 2 c ≤ canonicalValue 2 d

for every pair of admitted inputs. This proves computability; no efficient
complexity estimate for the bit encoding is claimed.

`serialImageValueOrderIso` identifies the entire admitted value range with
`Iio (ω*ω)`. Its ordinal position is

    V(k,n) ↦ ω*(k−1)+n.

Every ordinal below ω² occurs and the comparison law gives uniqueness.
This is a complete quotient theorem, not merely cofinality. The quotient
order type ω² does not identify the actual target values numerically with
ordinals below ω².

Two bundled endpoints keep the original problem's obligations visible:

- `serial_comparison_contract` gives original `valueIs`, computable
  comparison on all admitted codes, and the complete quotient in each
  pure-R₂ presentation.
- `serial_original_contract` gives these same admitted-domain obligations
  in an actual all-row presentation, using the original canonical values
  and their proved semantic specification.

The domain restriction is part of both statements. Neither asserts
`OriginalProblems.Patterns.ii3 2` for every valid order-two code.

## 4. The complementary one-pair shape domain

The effective pair-tail theorem applies to every valid original code c
with a unique proper adjacent row-two pair s→s+1, no other proper row-two
edge, and all proper row-one requirements ending at or before s+1.
The remaining points require only diagonal relations.

If n=`size c−(s+2)` and T=`firstTarget rows`, then

    canonicalValue 2 c = T+n.

A full forward prefix at the simultaneous first pair covers every allowed
row-one weakening. Every other cover must place the pair target at least
at T and pay at least one successor for each remaining carrier point.
Those bounds agree.

The structural recognizer `pairTailCodeTest` and the ≤, =, and < comparators
are primitive recursive. Original validity remains a separate condition.
The comparator scans only in-carrier adjacent positions, so unused extra
bits cannot change its answer. The complete value range is exactly
`{T+n | n∈ℕ}`, order-isomorphic to `Iio ω`.

| Domain | Admission | Redundant extra-bit aliases | Complete quotient |
|---|---|---|---|
| One-pair prefix and tail | Original validity plus the stated relation-shape predicate | Included when the in-carrier relations satisfy the predicate | ω |
| Serial unit codes | Exact numeric encoder image, with validity proved for every admitted code | Excluded unless the number is itself an encoder output | ω² |

The one-pair fragment also has its explicit ordinary-wrapper-plus-tail
source and encoder. Its bundled `pairTail_comparison_contract` proves the
three restricted comparison obligations for the whole stated shape domain.

## 5. Simultaneous minima and their transport

For a positive diagram P and anchor a, `minimumAbove rows P a` minimizes
each coordinate over covers lying strictly above a. Finite-diagram
reflection keeps a as a named parameter, so the common-top minimum theorem
holds relative to every anchor at which a cover exists.

`sumPat P Q` concatenates the carriers and retains each block's required
relations. If d is the greatest point of P, then

    minimumMap (sumPat P Q)
      = joinMap (minimumMap P) (minimumAbove Q (minimumMap P d)).

Every cover must place the first block wholly before the second. The law
therefore proves joint attainment of all coordinates and uniqueness of the
pointwise least positive cover for every coverable finite serial composition
of nonempty common-top blocks. Row-one constraints may be arbitrary inside
each block, and there may be arbitrarily many distinct proper row-two targets.

The semantic assumptions admit rows 1 and 2; richer admitted signatures and
additive presentations are allowed. Coverability is required for this
general theorem. The minimum definitions are noncomputable ordinal
definitions, separate from the primitive-recursive code comparison.

For the explicit serial codes, `RnCompositionalMinima` constructs the matching
serial tree and proves inverse finite-carrier casts and an equivalence of
all positive covers, including row zero. In every pure-R₂ presentation,
`serialCode_minimum_isLeast` proves that the original coordinate minimum
vector is an actual pointwise least cover. Coverability is discharged by
original-code validity. The greatest coordinate attains the original
unmarked `canonicalValue`.

`unitStack_minimum_succ` and `diagram_minimum_tail_succ` transport the full
constructor laws. This proves more than independent coordinate attainment:
all coordinate minima occur simultaneously in one cover. It does not
compute the individual ordinal coordinates or prescribe negative atoms.

## 6. Numerical calibration and the sharp gap

In every pure-R₂ presentation,

    a<b and rows 2 a b  imply
      ε₀*ω ≤ a and ε₀*(ω+1) ≤ b.

At a minimum proper target b, every proper source a obeys a+ε₀≤b.
The proof uses arbitrary late first-row chains at b, reached-tail locality
strictly below b, and chain-forest weights cofinal in ε₀. It does not identify
the calculator's arithmetic relation globally with semantic pure R₁.

The original `RnTopPoint.LeastPair` lower-bound predicate follows from the
presentation axioms. Its name does not assert the numerical pair itself.
The remaining proposed witness is

    rows 2 (ε₀*ω) (ε₀*ω+ε₀).

If established, it identifies both canonical first coordinates and numerically
calibrates the ordinary wrappers. No independent numerical lower-bound or
ancestor supplier would remain.

Every coverable finite positive pure-R₂ diagram designated at its greatest
point has least maximum below ε₀ or at least ε₀*(ω+1). Thus the interval

    [ε₀, ε₀*(ω+1))

contains no such least maximum. In particular ε₀*ω+δ is excluded for every
δ<ε₀. The high case is equivalent to a proper required row-two edge.
The gap concerns least maxima and does not exclude these ordinals as
internal coordinates.

## 7. Verification

| Enforced gate | Audited declarations | Required interfaces | Typed examples | Executable checks |
|---|---:|---:|---:|---:|
| `RnSerialMinimaAudit` | 41 theorem declarations | 31 | 12 | 0 |
| `RnSharpTargetAudit` | 20 theorem declarations | 18 | 10 | 0 |
| `RnEffectiveComparisonAudit` | 126 definitions and theorems | 21 | 8 | 6 |
| `RnCompositionalAudit` | 266 definitions and theorems, including 213 theorem declarations | 99 | 20 | 6 |
| Total for the last three columns | — | 169 | 50 | 12 |

The declaration columns use their actual gate conventions; the first two
count theorem declarations and the last two also audit definitions and
generated declarations. The effective gate imports its typed/executable
examples from `RnEffectivePairTailAudit`.

All eleven substantive modules, the executable-example module, and all
four gates were independently freshly rebuilt with Lean 4.32.0-rc1, without
warnings or errors. Axiom gates enforce transitive dependencies limited to
`propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, `native_decide`,
or new axioms occur. Receipts record frozen source hashes, actual command
results, and reproduction commands:

- [Serial receipt](../../../lean/verification/results/rn-serial-minima-20261214.json).
- [Sharp-target receipt](../../../lean/verification/results/rn-sharp-target-20261214.json).
- [Effective-comparison receipt](../../../lean/verification/results/rn-effective-pair-tail-20261214.json).
- [Compositional receipt](../../../lean/verification/results/rn-compositional-correspondence-20261214.json).

These are focused fresh rebuilds using existing dependency caches.
They are not a full-project rebuild.

## 8. Publication and preserved work

The first proof commit, `a2f1bb43f107143b4f3b9ae8fbdcca0b771a64de`,
has parent `8bf36320fc4ae3d0b054ed765f10db8a9334d1f9`.
Its twelve published files were fetched at that immutable commit and compared
exactly with the frozen local versions.

The second proof commit, `356172a8e851ccd55968bf501b48da0aa9bc45e3`,
has parent `fccc18dc19bfd573801f21363c0b1ba1e409a938`.
Its seventeen published files were likewise fetched and exactly compared.
This parent preserves the concurrent A-R1027 and A-R1028 work after the first
commit; A-R1024, A-R1025 and A-R1026 were already retained.

Both branch updates used expected-parent checks with force disabled.
The verification receipts distinguish their verification base from the
later publication parent. Concurrent changes did not modify the R_n proof
dependencies. The final programme update retains their entries.

All twenty preceding R_n source files in the local continuation were
matched to published Git blob hashes. The original Unity checkout,
Lineages checkout, and calculator checkout remained read-only. The editable
continuation's older local Git HEAD was retained; no reset or clean discarded
its work, and build outputs did not overwrite upstream cache symlinks.

## 9. Remaining mathematical boundary

The completed source family has finitely many ordinary unit roots followed
by one finite leaf tail. The next correspondence obligations concern
general limit-row placement, nested unit/limit interactions, cross-block
positive resemblance requirements, and the general literal raw-BLP bridge.
Exact signed constructor semantics are also separate from positive covering.

A-R1032 subsequently closed the numerical first-pair witness and exact
first-source equality: T₁=ε₀·(ω+1). Individual general ancestor coordinates
and explicit numerical formulas for T_k at k≥2 remain open.
The new comparison and quotient proofs do not depend on those formulas.

Coverage of all valid original codes by the Candidate A correspondence,
an intrinsic core extraction, transport of a suitable covering relation and WQO, simultaneous higher
rows and actual addition, and named upper/lower proof-theoretic reductions
remain separate obligations. The existing obstruction to unchanged
extent-cofinality at ε₀ persists; general E-compatibility still needs a
stated target operation.

The full I-1 programme additionally requires moving-ordinal semantics,
iteration/comparison, ambient invariance, and two-sided large-cardinal
calibration. The present complete fragment advances the original-code
comparison contract while preserving that broader scope.
