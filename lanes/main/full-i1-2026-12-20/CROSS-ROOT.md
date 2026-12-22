# CROSS-ROOT at the end of 21 December 2026

**The first deliverable is complete.** A tape in the recognized Mixed language now gives a chain name for its exact raw rank. This includes arbitrary legal children, index words, crossings, nesting and stage changes. The first possible root is exactly the canonical depth. At each root n the image of canonical codes with least root n is cofinal in that root.

**The full question is open.** At the epsilon base, given any valid tape P of rank x below the chain height H, compute an accepted pair denoting x. The additional results below cover a larger input class and isolate a remaining problem about actual limit calls. They assume no general theorem that every valid tape has rank.

## Which function to use

Import `LogicUnity.CrossRepo.RoadCrossRootCutCriterion` and open `LogicUnity.CrossRepo.RoadCrossRoot.Calc`. An address is a natural pair consisting of the root number and a path code. Acceptance and comparison are in the enclosing `RoadCrossRoot` namespace.

| Input | Operation | Guarantee |
|---|---|---|
| A raw tape at any supported base T | `transMixed T fuel P` | Eventually succeeds exactly on recognition by `Mixed.Normal.describe (T 5)`. Every success gives the actual rank and the least possible root. See [A-R2409](../../../tracks/A-reflection-algebra/notes/A-R2409.md). |
| A raw tape at the epsilon base | `qiName P` | Total Option function. Returns none exactly outside the recognized Mixed language. For the least path too, normalize the returned pair. See [A-R2410](../../../tracks/A-reflection-algebra/notes/A-R2410.md). |
| A canonical Mixed code | `qiCodeName p` | Injective order embedding, using the least path at the least root. See [A-R2410](../../../tracks/A-reflection-algebra/notes/A-R2410.md). |
| A larger class of raw tapes | `transFirst fuel P` | Eventually succeeds exactly on `CompositeInput P`. Its output is the lexicographically first name. Equal outputs characterize equality of ranks. See [A-R2419](../../../tracks/A-reflection-algebra/notes/A-R2419.md) and [A-R2420](../../../tracks/A-reflection-algebra/notes/A-R2420.md). |
| An arbitrary pair | `qiNormalize i` | Returns none exactly on rejection. Otherwise returns the first name of the same value. See [A-R2420](../../../tracks/A-reflection-algebra/notes/A-R2420.md). |
| An accepted name, a requested root | `qiRebase i n` | Returns the least path at n if one exists. Comparison with the name of the boundary decides existence. See [A-R2420](../../../tracks/A-reflection-algebra/notes/A-R2420.md). |

Fuel bounds the search stage. It gives no practical runtime guarantee. A failed finite search says nothing about later stages. The total functions use termination proofs and unbounded searches. [Small executable checks](SmokeCrossRoot.lean) exercise recognition, rejection and empty stages. Positive termination on the full stated classes is proved symbolically.

## How the translation works

1. A linked block carries every smaller power with an extra initial row still present. Literal placements give finite Cantor sums and make room for a further instruction. This supplies the needed construction for index words and children. See [A-R2404](../../../tracks/A-reflection-algebra/notes/A-R2404.md) and [A-R2405](../../../tracks/A-reflection-algebra/notes/A-R2405.md).
2. Normalize the expression. To perform a move, consider the already compiled operations higher in the order of stage, position and coefficient. Start from the one with largest value, or from the seed if there is none. The resulting fixed-point bounds justify the iteration and leave room for the next operation. See [A-R2407](../../../tracks/A-reflection-algebra/notes/A-R2407.md) through [A-R2409](../../../tracks/A-reflection-algebra/notes/A-R2409.md).
3. Use the largest stage in the normalized expression. The lower bound from a surviving move shows that every smaller root is impossible. The tape need not occur literally under the chosen root. See [A-R2410](../../../tracks/A-reflection-algebra/notes/A-R2410.md).
4. A second search enumerates checked derivations on the rows. Its leaves include Mixed, every endpoint of a finite chain walk, all valid pure tapes and the linked assemblies of [A-R2418](../../../tracks/A-reflection-algebra/notes/A-R2418.md). The outer rules include backwards valid unary calls, isolated addition with stable left side, and an ω-pointer on a stable isolated nonempty body. See [A-R2412](../../../tracks/A-reflection-algebra/notes/A-R2412.md) and [A-R2419](../../../tracks/A-reflection-algebra/notes/A-R2419.md).

Addition and right multiplication by ω work throughout the chain. [A-R2413](../../../tracks/A-reflection-algebra/notes/A-R2413.md) treats the pure initial segment in both directions. [A-R2414](../../../tracks/A-reflection-algebra/notes/A-R2414.md) through [A-R2417](../../../tracks/A-reflection-algebra/notes/A-R2417.md) supply multiplication, exponentiation with base ω and the leading logarithm below ε_(ω^ω). Epsilon enumeration works on indices below ω^ω, with an inverse on its image. This bound comes from a verified seven-call construction in the fixed prefix. It is a sufficient bound.

## The residual to work on

[LimitLaw](../../../lean/LogicUnity/CrossRepo/RoadCrossRootLocalLimit.lean) and [compileLimit](../../../lean/LogicUnity/CrossRepo/RoadCrossRootLocalEquivalence.lean) give a concrete interface. A program sees the actual parent tape P, a stage n, and a partial table of canonical names for children `E P (j+1)`. It must satisfy two conditions on valid limit parents of rank below H.

* Every success using true answers must name the parent's rank.
* For each parent outside the known closure, some finite k must suffice. At every stage n ≥ k the rule succeeds on any true table containing the first k answers.

The compiler first runs the known translator, handles unary steps itself and supplies larger finite tables by recursion. Induction on calls synchronizes all entries needed for each success. The converse transformation ignores the table. These are explicit transformations between programs. The bare existential equivalence over Lean functions supplies no computable witness. See [A-R2421](../../../tracks/A-reflection-algebra/notes/A-R2421.md).

If the current translator misses any promised input, some reachable missed limit has all immediate children translated. At such a limit `lowerCut P j` semidecides that a named value lies strictly below the unknown rank. [MissingLimit.unique_graph](../../../lean/LogicUnity/CrossRepo/RoadCrossRootCutCriterion.lean) specifies the unique answer by a computable normalization test and agreement of strict cuts, with a universal then existential number quantifier. Selecting the answer computably is still open. No missed input is assumed to exist.

A rule using just an arbitrary increasing stream of canonical child names cannot determine the supremum from finitely many queries. The naturals and a stream switching to ω+j after the last query agree on every queried entry and have distinct suprema below ε₀. This argument leaves open a rule using the parent rows or the special form of E expansions. See [A-R2422](../../../tracks/A-reflection-algebra/notes/A-R2422.md).

## Verification

The [progress record](PROGRESS.md) links each scoped Lake build's declaration checker. The [combined checker](Check2358.lean) includes 95 CROSS-ROOT modules with 1,831 declarations including 1,145 theorems, alongside the evening's signed I and RANK modules. It rejects added axioms and dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. The unchanged earlier M1 proof is included in the CROSS-ROOT count.
