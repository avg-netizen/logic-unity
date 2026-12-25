# order-three-plain (lane F, 25 December 2026)

The results on order 3 in a form that can be checked without knowing this repository [Lean, no hypotheses]. **Only one file has to be read:** `lean/LogicUnity/CrossRepo/RoadOrderThreePlain.lean`. It imports mathlib only and has definitions and statements; the one conjunction of all statements is `Results`. It is proved as `OrderThree.orderThree` in `RoadOrderThreePlainProof.lean`; axioms propext, Classical.choice, Quot.sound.

| File | Content |
|---|---|
| `RoadOrderThreePlain` | 34 definitions and structures, 15 statements; the only proofs are that the recursion for ≤ₖ goes down, and its equation `le_iff` |
| `RoadOrderThreePlainBase` | `le_canon`: the relation ≤ₖ defined there is row k of the project (`canon (· ≤ n) plus`), for all n, 1 ≤ k ≤ n, with and without addition |
| `RoadOrderThreePlainSets` | patterns, finite sets of ordinals, the pure gap |
| `RoadOrderThreePlainProof` | walls, values, core, law; `orderThree` |

Built, no name clashes. Rows 33, 35, 36, 37 not touched; no safeguard stop. The proofs are bridges to theorems that were there. **One is new:** the pure core has a gap for every n ≥ 3 also when it is defined by isomorphisms (`gap_pure`); so far this was proved for coverings, and for isomorphisms with n = 3 only.

## 1. Definitions and their printed source

C01 = Carlson, Elementary patterns of resemblance, 2001. C09 = Carlson, Patterns of resemblance of order 2, 2009. W18 = Wilken, Pure patterns of order 2. W20 = Wilken, A glimpse of Σ₃-elementarity.

| Notion | Name | Printed |
|---|---|---|
| Σₖ-formula | `IsSigma` | usual |
| α ≤ₖ β by recursion on β, pure | `Le n false` | W18 pp. 1–2 (order 2); W20 p. 420 (order 2), p. 425 (Rₙ) |
| the same with the graph of + | `Le n true` | C01, introduction (order 1); C09, text after Definition 5.2 (order 2, there called preliminary) |
| pure pattern | `Pattern` | C01 Definition 10.1 (order 1); W18, respecting forests (order 2) |
| pattern with addition | `PatternAdd` | C09 Definition 5.6 (order 2) |
| covering of a pattern | `Covers`, `CoversAdd` | C01 Definition 5.1; C09 Definition 5.2; W20 p. 417 |
| exact copy | `Copies`, `CopiesAdd` | isomorphism onto a (closed) substructure |
| closed set | `Closed` | C09 Definition 2.3 |
| isominimal; core | `Isominimal`; `Core` | C09 Definition 2.6 |
| isominimal; core | `LeastIso`; `LeastCore` | W20 p. 421 |
| minimal for coverings | `CovMinimal`, `CovCore` | not printed; ours |
| hard wall, value, `EnumWalls`, `First` | `Wall`, `Value`, `ValueAdd` | not printed; ours |

## 2. Statements

"Order 3" without addition is pure R₃. No statement of order 3 is printed, as far as we know; the last column names the printed statement of lower order, or the notion used.

| Statement | Name | Follows |
|---|---|---|
| Every pattern of order 3 has an exact copy that lies pointwise below all its coverings | `LeastCopy` | notions of W20 |
| Every minimal covering of such a pattern is exact, and there is only one | `MinimalExactUnique` | the same |
| Relations on a finite linear order are those of a set of ordinals in R₃ if and only if they form a pattern | `Occurs` | the same |
| These three with addition, for order 2 and 3 | `LeastCopyAdd`, `MinimalExactUniqueAdd`, `OccursAdd` | C09 Lemma 15.11, Theorem 14.10 (order 2) |
| A finite closed set has an isomorphic copy that is isominimal and below all coverings (order 3, both languages; order 2 with addition) | `LeastCopySet` | C09 Definition 2.6 |
| Carlson's and Wilken's isominimal sets are the same (same orders) | `SameNotion` | C09 Definition 2.6; W20 p. 421 |
| Isomorphisms and coverings give the same core of order 3, both languages | `CoresAgree` | C09 Definition 2.6 |
| Pure order 3: the hard walls are exactly the largest points of minimal coverings of patterns | `WallsAreValues` | ours |
| With addition, for every n ≥ 3, some hard wall below a point of the core is no such point | `WallsNotValues` | ours |
| The core has a gap for every n ≥ 3: pure, for both printed definitions of the core; with addition, for the core by coverings, and for n = 3 for the core by isomorphisms | `Gap` | W20 p. 438 says of R₃ that the core is not an initial segment |
| The supremum of the core of pure R₃ is not in the core, and is the least ordinal that is ≤₁ every later one | `CoreBound` | ours |
| The hard walls of R₃ have exactly one increasing enumeration by an initial segment of the ordinals; its length is above Γ₀ | `WallsEnumerated` | ours |
| The law: w(γ + ω^α) = κ + w(α) for α < γ + ω^α; w(φ_ζ(x)) = κ·ω^ζ + κ·ζ + w(e) + w(d) for 0 < ζ, x < φ_ζ(x), ζ < φ_ζ(x), e and d the last exponents of ζ and x; only 0 and the strongly critical numbers are of neither form; explicit up to Γ₀ | `WallLaw` | ours |

κ is the least ordinal that is ≤₁ the wall. At strongly critical numbers above 0 no law is stated.

## 3. Where our notions and the printed ones differ

Settled in Lean:

1. **Isominimal.** Carlson: no other closed copy lies pointwise below. Wilken: the set lies below every copy. The same for order 3 (`SameNotion`). For order n ≥ 4 only one direction is clear; the pure gap is stated so that it holds for both.
2. **Copies or coverings.** Our earlier files define the core for general n by coverings. For order 3 this is the printed core (`CoresAgree`). For n ≥ 4 this is not known. So with addition and n ≥ 4 the gap is proved for our core only, not for the printed one.
3. **`presents`.** The project had defined ≤ₖ by blocks of quantifiers and its own matrices. The plain file has mathlib's formulas; `le_canon` shows that nothing changes.

Not settled in Lean, by hand or by reading:

4. **Carlson 2009 uses another relation for order 2.** His Definition 5.4 takes ≤ₙ^∞ (Definition 5.3, by finite sets and coverings) and not Σₙ. He writes that the equivalence will be established elsewhere. Our relation is the one by Σₙ, his preliminary one. We do not claim the results for ≤ₙ^∞.
5. **Closed.** Carlson 2001 asks for 0, all components and all partial sums. Ours is the weaker condition of 2009 (a member that is a sum of two smaller ordinals is a sum of two smaller members). So we have more closed sets and more copies to compare with. C09 remarks after Definition 2.6 that leaving out closedness does not change the core in the cases of interest there. We have not proved this for order 3.
6. **Zero.** Carlson's language has the constant 0, and in 2001 a pattern must contain it. Here 0 may be missing. If it is there, it goes to 0, since it is the only x with x + x = x. By hand: adding 0 to a closed set changes nothing in copies and coverings.
7. **Sets that are not closed.** The introduction of C01 lets isominimal range over all finite substructures. Here, as in C09, only closed ones count. In the pure language there is no difference.
8. **Arithmetic part.** C09 asks for an arithmetic structure with respect to R₀, C01 for an additive structure (Definition 3.1). `Sums` gives lists of terms instead. That it describes exactly the finite closed sets is `frame_iff` in the project (N:patterns-add-occur); the equivalence with the printed conditions was compared by reading only.
9. **Order 3 with addition** is nowhere printed as a definition that we know of. We add one row to Definition 5.6 in the same way: ≤₃ respects ≤₂.
10. **Forests.** Wilken and Carlson 2001 ask for forests. Here: reflexive, transitive, contained in ≤, and respecting the row before. The forest property follows: two predecessors x ≤ y of z satisfy x ≤ₖ y.
11. **Formulas.** Σₖ is meant with a matrix without quantifiers and blocks in front, as in Wilken ("without bounded quantification"). Closure under ∧ and ∨ is not built in; up to equivalence it makes no difference.
12. **Size.** Ordinals are those of mathlib's first universe, not all ordinals of a set theory. Patterns live on types of the lowest universe; every finite order has such a copy.
13. **The empty pattern** is allowed. It has no value.
14. **Numbers of rows.** `Pattern n` and `Covers n` look at `P 1`, …, `P n` only; `P 0` and later ones are ignored. `row k` in the language is ≤ₖ₊₁.
